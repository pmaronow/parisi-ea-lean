module
public import Parisi.ComparisonRecursion.Statements.Path

namespace Parisi.ComparisonRecursion.Proofs

open MeasureTheory

private def coordPerm {X : Type} [MeasurableSpace X] (τ : Equiv.Perm ℕ) :
    (ℕ → X) ≃ᵐ (ℕ → X) where
  toFun σ n := σ (τ n)
  invFun σ n := σ (τ.symm n)
  left_inv σ := funext fun n => by simp
  right_inv σ := funext fun n => by simp
  measurable_toFun := measurable_pi_iff.mpr (fun n => measurable_pi_apply (τ n))
  measurable_invFun := measurable_pi_iff.mpr (fun n => measurable_pi_apply (τ.symm n))

private lemma coordPerm_eq {X : Type} [MeasurableSpace X] (τ : Equiv.Perm ℕ) (σ : ℕ → X) :
    coordPerm τ σ = fun n => σ (τ n) := by
  funext n
  rfl

private lemma replicas_map_coordPerm {X : Type} [MeasurableSpace X] (G : Parisi.Law X)
    (τ : Equiv.Perm ℕ) :
    (Parisi.replicas G).toMeasure.map (coordPerm τ) = (Parisi.replicas G).toMeasure := by
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ => X)
    (fun _ : ℕ => G.toMeasure) τ.symm
  have hf : (coordPerm τ : (ℕ → X) → (ℕ → X)) = Equiv.piCongrLeft (fun _ : ℕ => X) τ.symm := by
    funext σ n
    simp [coordPerm, Equiv.piCongrLeft_apply]
  show (Measure.infinitePi fun _ : ℕ => G.toMeasure).map (coordPerm τ) =
    Measure.infinitePi fun _ : ℕ => G.toMeasure
  rw [hf]
  exact h

private lemma integral_replicas_coordPerm {X : Type} [MeasurableSpace X] (G : Parisi.Law X)
    (τ : Equiv.Perm ℕ) (F : (ℕ → X) → ℝ) :
    ∫ σ, F σ ∂(Parisi.replicas G).toMeasure =
      ∫ σ, F (fun n => σ (τ n)) ∂(Parisi.replicas G).toMeasure := by
  have key : ∫ y, F y ∂((Parisi.replicas G).toMeasure.map (coordPerm τ)) =
      ∫ x, F (coordPerm τ x) ∂(Parisi.replicas G).toMeasure :=
    integral_map_equiv _ _
  rw [replicas_map_coordPerm] at key
  simp only [coordPerm_eq] at key
  exact key

private def sendPair (a c : ℕ) : Equiv.Perm ℕ :=
  (Equiv.swap a 0).trans (Equiv.swap 1 (Equiv.swap a 0 c))

private lemma sendPair_fst (a c : ℕ) (h : a ≠ c) : sendPair a c a = 0 := by
  have hc : Equiv.swap a 0 c ≠ 0 := by
    intro hc0
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hc0
    exact h hc0.symm
  show Equiv.swap 1 (Equiv.swap a 0 c) (Equiv.swap a 0 a) = 0
  rw [Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne (by norm_num) hc.symm

private lemma sendPair_snd (a c : ℕ) : sendPair a c c = 1 := by
  show Equiv.swap 1 (Equiv.swap a 0 c) (Equiv.swap a 0 c) = 1
  exact Equiv.swap_apply_right _ _

private lemma row_of_u {d : Parisi.Dim} {L : Parisi.Side} (s : Parisi.Torus d L)
    (σ σ' : ℕ → Parisi.Spin (Parisi.Torus d L)) (a c a' c' : ℕ)
    (h : Parisi.u σ a c = Parisi.u σ' a' c') :
    Parisi.Spatial.row s a c σ = Parisi.Spatial.row s a' c' σ' := by
  funext x
  simp only [Parisi.Spatial.row, Parisi.Spatial.raw, Parisi.Spatial.phiDiff, h]

private lemma u_coordPerm {V : Type} (σ : ℕ → Parisi.Spin V) (τ : Equiv.Perm ℕ) (a c : ℕ)
    (ha : τ a = 0) (hc : τ c = 1) :
    Parisi.u (fun n => σ (τ n)) a c = Parisi.u σ 0 1 := by
  funext x
  simp only [Parisi.u, ha, hc]

public theorem CRMarginal : Parisi.CRMarginalStatement := by
  intro d L b s m z hz G
  have hne : z.2 ≠ z.1 := ne_of_lt hz
  have hτa : sendPair z.2 z.1 z.2 = 0 := sendPair_fst z.2 z.1 hne
  have hτc : sendPair z.2 z.1 z.1 = 1 := sendPair_snd z.2 z.1
  have key := integral_replicas_coordPerm G (sendPair z.2 z.1) (Parisi.crPower b s m z)
  rw [key]
  congr 1
  funext σ
  show |Parisi.Spatial.row s z.2 z.1 (fun n => σ (sendPair z.2 z.1 n)) b| ^ (2 * m) =
    |Parisi.Spatial.row s 0 1 σ b| ^ (2 * m)
  rw [row_of_u s (fun n => σ (sendPair z.2 z.1 n)) σ z.2 z.1 0 1
    (u_coordPerm σ (sendPair z.2 z.1) z.2 z.1 hτa hτc)]

end Parisi.ComparisonRecursion.Proofs
