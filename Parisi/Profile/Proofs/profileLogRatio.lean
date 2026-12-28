module
public import Parisi.Profile.Statements.Addition

namespace Parisi.Profile.Proofs

open MeasureTheory

private theorem boltzmann_cosh_integral (V : Type) [Fintype V] [DecidableEq V]
    (D Y : Spin V → ℝ) (Z : ℝ)
    (hsing : ∀ τ, (boltzmann D).toMeasure.real {τ} = Real.exp (D τ) / partition D)
    (hZdef : Z = ∑ τ, Real.exp (D τ) * (2 * Real.cosh (Y τ))) :
    ∫ τ, 2 * Real.cosh (Y τ) ∂(boltzmann D).toMeasure = Z / partition D := by
  have hi : Integrable (fun τ => 2 * Real.cosh (Y τ)) (boltzmann D).toMeasure :=
    Integrable.of_finite
  rw [integral_fintype hi, hZdef, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro τ _
  rw [hsing τ, smul_eq_mul]
  ring

public theorem profileLogRatio : Parisi.profileLogRatioStatement := by
  intro V _ _ D Y Z hP hZ hsing hZdef
  have hint := boltzmann_cosh_integral V D Y Z hsing hZdef
  rw [hint, Real.log_div hZ.ne' hP.ne']

end Parisi.Profile.Proofs
