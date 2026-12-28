module
public import Parisi.WeightedInterpolation.Statements.Comparison
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi.WeightedInterpolation

theorem rateFormula_of_insertion (hd : ArcDerivativeStatement) (hi : ProductIntegralStatement)
    (hp : ProductInsertionStatement) (reduce : RateReductionStatement) : RateFormulaStatement := by
  intro S _ w hw n U V u hu
  obtain ⟨hf, hg, _⟩ := hi S w hw n U V (Real.sqrt u) (Real.sqrt (1-u))
  obtain ⟨h1, h2⟩ := hp S w hw n U V _ _ (Real.sqrt_pos.mpr hu.1)
    (Real.sqrt_pos.mpr (sub_pos.mpr hu.2))
  have he : (∫ z, velocity w U V u z ∂joint n) = rate w U V u :=
    reduce _ _ _ _ hf hg u hu _ _ h1 h2
  rw [← he]
  exact (hd S w hw n U V u hu).2

theorem rateBound_of_order (hi : ProductIntegralStatement) (hk : GibbsCostStatement) :
    RateBoundStatement := by
  intro S _ w hw n U V D horder hdiag u
  let s := Real.sqrt u
  let t := Real.sqrt (1-u)
  have h := (hi S w hw n U V s t).2.2
  have hle := integral_mono ((h (gram U)).sub (h (gram V))) (integrable_const D)
    (fun z => (hk S w hw (mix U V s t z)).2 _ _ D horder hdiag)
  rw [integral_sub' (h (gram U)) (h (gram V)), integral_const, probReal_univ, one_smul] at hle
  exact div_le_div_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 2)

theorem factorComparison_of_rate (hc : ArcContinuityStatement) (hd : RateFormulaStatement)
    (hb : RateBoundStatement) : FactorComparisonStatement := by
  intro S _ w hw n U V D ho hdiag
  obtain ⟨u, _, he⟩ := exists_hasDerivAt_eq_slope (expectation w U V) (rate w U V)
    zero_lt_one (hc S w hw n U V).1 (hd S w hw n U V)
  have h := hb S w hw n U V D ho hdiag u
  rw [he, sub_zero, div_one] at h
  exact sub_le_iff_le_add'.mp h

end Parisi.WeightedInterpolation
