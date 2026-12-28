module
public import Parisi.ShiftedFields.Statements.Scalar
import Mathlib.Tactic.Ring

public section
open MeasureTheory InformationTheory
namespace Parisi

theorem sfLikelihood_of_density (ratio : sfDensityRatioStatement) (formula : sfLogRatioStatement)
    (square : sfGaussianSquareStatement) (integrate : sfIntegrateQuadStatement) :
    sfLikelihoodStatement := by
  intro γ u hγ hu
  have hs := add_pos_of_pos_of_nonneg hγ hu
  obtain ⟨hac, hll⟩ := ratio _ _ hs hγ
  have heq : llr (sfNormal (γ + u)) (sfNormal γ) =ᵐ[sfNormal (γ + u)] sfQuadratic γ u :=
    hll.trans (Filter.Eventually.of_forall (formula γ u hγ hu))
  obtain ⟨hi, hm⟩ := square _ hs.le
  obtain ⟨hint, hval⟩ := integrate γ u hγ hu _ hi hm
  exact ⟨hac, hint.congr heq.symm, (integral_congr_ae heq).trans hval⟩

theorem sfScalarKL_of_likelihood (h : sfLikelihoodStatement) : sfScalarKLStatement := by
  intro γ u hγ hu
  obtain ⟨hac, hi, hv⟩ := h γ u hγ hu
  rw [klDiv_of_ac_of_integrable hac hi, hv, probReal_univ, probReal_univ, add_sub_cancel_right]

theorem sfUnitBound_of_log (h : sfLogBoundStatement) : sfUnitBoundStatement := by
  intro γ u hγ hu
  calc
    sfCost γ u ≤ (u / γ) ^ 2 / 2 / 2 :=
      div_le_div_of_nonneg_right (h _ (div_nonneg hu hγ.le)) (by norm_num)
    _ = u ^ 2 / (4 * γ ^ 2) := by rw [div_pow]; ring

end Parisi
