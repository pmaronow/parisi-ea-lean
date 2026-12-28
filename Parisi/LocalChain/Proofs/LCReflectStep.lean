module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem identity_reflect {d : Dim} {L : Side} (a r x y : Torus d L) :
    identity d L x y = identity d L (a - r - x) (a - r - y) := by
  by_cases h : x = y
  · subst h
    simp [identity]
  · have h' : a - r - x ≠ a - r - y := fun h2 => h (sub_right_inj.mp h2)
    simp [identity, h, h']

private theorem chainOK_of_sub {d : Dim} {L : Side} {J K : Chain d L} {r : Torus d L}
    {n R : ℕ} (hsub : ∀ f, f ∈ K → f ∈ J) (h : chainOK J r n R) : chainOK K r n R :=
  fun C hC => h C (hsub _ hC)

private theorem reflect_aux (hF : Parisi.LCFactorReflectionStatement)
    (hM : Parisi.LCMulCovStatement) {d : Dim} {L : Side} (r : Torus d L) (n R : ℕ)
    (q : Bool) (hq : q = false → SpectrumFacts d L) :
    ∀ (J : Chain d L), chainOK J r n R → ∀ σ x y a,
      matrix J (flipped σ a) q x y = matrix J σ q (a - r - x) (a - r - y) := by
  unfold Parisi.LCFactorReflectionStatement at hF
  unfold Parisi.LCMulCovStatement at hM
  intro J
  induction J with
  | nil =>
    intro _ σ x y a
    exact identity_reflect a r x y
  | cons f J ih =>
    intro hJ σ x y a
    have hJ' : chainOK J r n R :=
      chainOK_of_sub (fun g hg => List.mem_cons_of_mem f hg) hJ
    have hf : chainOK [f] r n R :=
      chainOK_of_sub (fun g hg => by
        rw [List.mem_singleton] at hg
        rw [hg]
        simp) hJ
    have hA : ∀ u v, factorValue q (flipped σ a) f u v =
        factorValue q σ f (a - r - u) (a - r - v) :=
      fun u v => hF f r n R hf q hq σ u v a
    have hB : ∀ u v, matrix J (flipped σ a) q u v = matrix J σ q (a - r - u) (a - r - v) :=
      fun u v => ih hJ' σ u v a
    exact hM (factorValue q (flipped σ a) f) (matrix J (flipped σ a) q)
      (factorValue q σ f) (matrix J σ q) (Equiv.subLeft (a - r)) hA hB x y

public theorem LCReflectStep : Parisi.LCReflectStepStatement := by
  unfold Parisi.LCReflectStepStatement
  intro hF hM
  unfold Parisi.LCReflectStatement
  intro d L J r n R hJ q hq σ x y a
  exact reflect_aux hF hM r n R q hq J hJ σ x y a

end Parisi.LocalChain.Proofs

namespace Parisi

public theorem LCReflectStep : Parisi.LCReflectStepStatement :=
  Parisi.LocalChain.Proofs.LCReflectStep

end Parisi
