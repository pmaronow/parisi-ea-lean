module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma transport_integral {d : Parisi.Dim} {L : Parisi.Side}
    (A : (Parisi.Torus d L → ℝ) → (Parisi.Torus d L → ℝ))
    (hA : Parisi.auxPathProjPreserves A)
    (hlin : ∀ x y : Parisi.Torus d L → ℝ, ∀ c : ℝ, A (x + c • y) = A x + c • A y)
    (f g : (Parisi.Torus d L → ℝ) → ℝ) (hfg : ∀ w, f (A w) = g w)
    (x : Parisi.Torus d L → ℝ) (c : ℝ) :
    ∫ y, f (fun a => A x a + c * y a) ∂(Parisi.iid (Parisi.Torus d L)).toMeasure =
      ∫ y, g (fun a => x a + c * y a) ∂(Parisi.iid (Parisi.Torus d L)).toMeasure := by
  obtain ⟨hAe, hAm⟩ := hA
  have hcomp := hAm.integral_comp hAe (fun y => f (fun a => A x a + c * y a))
  refine hcomp.symm.trans ?_
  congr 1
  funext w
  have e0 : (fun a => x a + c * w a) = x + c • w := funext fun a => by simp [smul_eq_mul]
  have e : (fun a => A x a + c * A w a) = A (fun a => x a + c * w a) := by
    rw [e0, hlin]
    funext a
    simp [smul_eq_mul]
  show f (fun a => A x a + c * A w a) = g (fun a => x a + c * w a)
  rw [e, hfg]

private lemma backward_equiv {d : Parisi.Dim} {L : Parisi.Side}
    (H H' : Parisi.Spin (Parisi.Torus d L) → ℝ)
    (A : (Parisi.Torus d L → ℝ) → (Parisi.Torus d L → ℝ))
    (hA : Parisi.auxPathProjPreserves A)
    (hlin : ∀ x y : Parisi.Torus d L → ℝ, ∀ c : ℝ, A (x + c • y) = A x + c • A y)
    (g : Equiv.Perm (Parisi.Spin (Parisi.Torus d L)))
    (hH : ∀ τ, H' (g τ) = H τ)
    (htw : ∀ x τ, Parisi.Spatial.twist (fun _ => 1) (A x) (g τ) =
      Parisi.Spatial.twist (fun _ => 1) x τ) :
    ∀ (j : ℕ) (x : Parisi.Torus d L → ℝ),
      Parisi.Spatial.backward H' 1 j (A x) = Parisi.Spatial.backward H 1 j x := by
  intro j
  induction j with
  | zero =>
    intro x
    show Real.log (Parisi.partition (fun σ => H' σ + Parisi.Spatial.twist (fun _ => 1) (A x) σ)) =
      Real.log (Parisi.partition (fun σ => H σ + Parisi.Spatial.twist (fun _ => 1) x σ))
    congr 1
    unfold Parisi.partition
    refine (Equiv.sum_comp g
      (fun σ => Real.exp (H' σ + Parisi.Spatial.twist (fun _ => 1) (A x) σ))).symm.trans ?_
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [hH, htw]
  | succ j ih =>
    intro x
    have key : ∀ m : ℝ,
        ∫ y, Real.exp (m * Parisi.Spatial.backward H' 1 j (fun a => A x a + 1 * Real.sqrt
            (Parisi.Spatial.delta d) * y a)) ∂(Parisi.iid (Parisi.Torus d L)).toMeasure =
          ∫ y, Real.exp (m * Parisi.Spatial.backward H 1 j (fun a => x a + 1 * Real.sqrt
            (Parisi.Spatial.delta d) * y a)) ∂(Parisi.iid (Parisi.Torus d L)).toMeasure :=
      fun m => transport_integral A hA hlin
        (fun w => Real.exp (m * Parisi.Spatial.backward H' 1 j w))
        (fun w => Real.exp (m * Parisi.Spatial.backward H 1 j w))
        (fun w => by simp only [ih]) x (1 * Real.sqrt (Parisi.Spatial.delta d))
    have := key (((Parisi.Spatial.levels d : ℝ) - ((j + 1 : ℕ) : ℝ)) /
      Parisi.Spatial.levels d)
    exact congrArg (fun t => Real.log t /
      (((Parisi.Spatial.levels d : ℝ) - ((j + 1 : ℕ) : ℝ)) / Parisi.Spatial.levels d)) this

public theorem auxPathProjLog : Parisi.auxPathProjLogStatement := by
  unfold Parisi.auxPathProjLogStatement
  intro d L A g T hAct p z σ
  obtain ⟨hA, hlin, htw, hE, hpath⟩ := hAct
  have hk : ∀ k : ℕ,
      Parisi.Spatial.levelFun p (T z) 1 k
          (fun a => 1 * A (Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) k) a) =
        Parisi.Spatial.levelFun p z 1 k
          (fun a => 1 * Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) k a) := by
    intro k
    have e1 : (fun a => (1 : ℝ) * A (Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) k) a) =
        A (Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) k) :=
      funext fun a => one_mul _
    have e2 : (fun a => (1 : ℝ) * Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) k a) =
        Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) k :=
      funext fun a => one_mul _
    rw [e1, e2]
    exact backward_equiv
      (Parisi.profileEnergy p (Parisi.torusK d L) (Parisi.Spatial.noisePart z))
      (Parisi.profileEnergy p (Parisi.torusK d L) (Parisi.Spatial.noisePart (T z))) A hA hlin g
      (fun τ => hE p z τ) htw (Parisi.Spatial.depth d - k)
      (Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) k)
  have hsum : ∑ k ∈ Finset.range (Parisi.Spatial.levels d),
      Parisi.Spatial.levelFun p (T z) 1 k
          (fun a => 1 * A (Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) k) a) =
        ∑ k ∈ Finset.range (Parisi.Spatial.levels d),
          Parisi.Spatial.levelFun p z 1 k
            (fun a => 1 * Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) k a) :=
    Finset.sum_congr rfl fun k _ => hk k
  simp only [Parisi.Spatial.pathLog, hpath]
  rw [hE, htw, hsum]

end Parisi.AuxPath.Proofs
