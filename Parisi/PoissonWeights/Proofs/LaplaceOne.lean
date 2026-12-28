module
public import Parisi.PoissonWeights.Statements.Slots

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory Filter
open scoped ENNReal

theorem expMinus_le_one_aux (s : ℝ≥0∞) : Parisi.Cascade.expMinus s ≤ 1 := by
  unfold Parisi.Cascade.expMinus
  split_ifs
  · exact zero_le
  · rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    exact neg_nonpos.mpr ENNReal.toReal_nonneg

theorem expMinus_eq_one_aux {s : ℝ≥0∞} (h : Parisi.Cascade.expMinus s = 1) : s = 0 := by
  unfold Parisi.Cascade.expMinus at h
  split_ifs at h with hs
  · exact absurd h zero_ne_one
  · rw [ENNReal.ofReal_eq_one, Real.exp_eq_one_iff] at h
    have ht : s.toReal = 0 := neg_eq_zero.mp h
    rcases (ENNReal.toReal_eq_zero_iff s).mp ht with h0 | h0
    · exact h0
    · exact absurd h0 hs

public theorem LaplaceOne : Parisi.PoissonWeights.LaplaceOneStatement := by
  unfold Parisi.PoissonWeights.LaplaceOneStatement
  intro Ω _ μ Z _ hI
  have hle : (fun x => Parisi.Cascade.expMinus (Z x)) ≤ᵐ[μ.toMeasure] (fun _ => (1 : ℝ≥0∞)) :=
    Eventually.of_forall (fun x => expMinus_le_one_aux (Z x))
  have hconst : ∫⁻ _x, (1 : ℝ≥0∞) ∂μ.toMeasure = 1 := by simp
  have hfin : ∫⁻ x, Parisi.Cascade.expMinus (Z x) ∂μ.toMeasure ≠ ∞ := by
    rw [hI]
    exact ENNReal.one_ne_top
  have hgf : ∫⁻ _x, (1 : ℝ≥0∞) ∂μ.toMeasure ≤ ∫⁻ x, Parisi.Cascade.expMinus (Z x) ∂μ.toMeasure :=
    (hconst.trans hI.symm).le
  have heq : (fun x => Parisi.Cascade.expMinus (Z x)) =ᵐ[μ.toMeasure] (fun _ => (1 : ℝ≥0∞)) :=
    ae_eq_of_ae_le_of_lintegral_le hle hfin aemeasurable_const hgf
  filter_upwards [heq] with x hx
  exact expMinus_eq_one_aux hx

end Parisi.PoissonWeights.Proofs
