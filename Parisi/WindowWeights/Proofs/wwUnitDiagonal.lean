module
public import Parisi.WindowWeights.Statements.Expansion

namespace Parisi.WindowWeights.Proofs

private lemma ww_sign_sq (b : Bool) : Parisi.sign b ^ 2 = 1 := by
  cases b <;> norm_num [Parisi.sign]

private lemma ww_u_sq {V : Type} (σ : ℕ → Parisi.Spin V) (y : V) :
    Parisi.u σ 0 1 y * Parisi.u σ 0 1 y = 1 := by
  unfold Parisi.u
  calc Parisi.sign (σ 0 y) * Parisi.sign (σ 1 y) * (Parisi.sign (σ 0 y) * Parisi.sign (σ 1 y))
      = Parisi.sign (σ 0 y) ^ 2 * Parisi.sign (σ 1 y) ^ 2 := by ring
    _ = 1 := by simp [ww_sign_sq]

public theorem wwUnitDiagonal : Parisi.wwUnitDiagonalStatement := by
  intro V P y
  show Parisi.average P (fun σ => Parisi.u σ 0 1 y * Parisi.u σ 0 1 y) = 1
  have h : (fun σ : ℕ → Parisi.Spin V => Parisi.u σ 0 1 y * Parisi.u σ 0 1 y) =
      fun _ => (1 : ℝ) :=
    funext fun σ => ww_u_sq σ y
  rw [h]
  simp [Parisi.average, MeasureTheory.integral_const, MeasureTheory.probReal_univ]

end Parisi.WindowWeights.Proofs
