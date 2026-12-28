module
public import Parisi.SingleTransfer.Statements.Smoothing
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private lemma st_density_factor {I : Type} [Fintype I] (a y : I → ℝ) :
    Parisi.ST.Sm.density a y =
      Real.exp (-(Parisi.Local.sqNorm a) / 2) * Real.exp (Parisi.Local.lin a y) := by
  unfold Parisi.ST.Sm.density
  rw [← Real.exp_add]
  congr 1
  ring

private lemma st_density_continuous {I : Type} [Fintype I] (a : I → ℝ) :
    Continuous (fun y : I → ℝ => Parisi.ST.Sm.density a y) := by
  have hlin : Continuous (fun y : I → ℝ => Parisi.Local.lin a y) := by
    unfold Parisi.Local.lin
    exact continuous_finsetSum Finset.univ
      (fun i _ => continuous_const.mul (continuous_apply i))
  have hexp : Continuous (fun y : I → ℝ =>
      Real.exp (Parisi.Local.lin a y - Parisi.Local.sqNorm a / 2)) :=
    (hlin.sub continuous_const).rexp
  exact hexp

private lemma st_weight_measurable {I : Type} [Fintype I] (a : I → ℝ) :
    Measurable (fun y : I → ℝ => ENNReal.ofReal (Parisi.ST.Sm.density a y)) :=
  ENNReal.measurable_ofReal.comp (st_density_continuous a).measurable

private lemma st_toReal_weight {I : Type} [Fintype I] (a y : I → ℝ) :
    (ENNReal.ofReal (Parisi.ST.Sm.density a y)).toReal =
      Real.exp (-(Parisi.Local.sqNorm a) / 2) * Real.exp (Parisi.Local.lin a y) := by
  have h0 : 0 ≤ Parisi.ST.Sm.density a y := (Real.exp_pos _).le
  rw [ENNReal.toReal_ofReal h0, st_density_factor]

private lemma st_weighted_integrand {I : Type} [Fintype I] (g : (I → ℝ) → ℝ) (a : I → ℝ) :
    (fun y : I → ℝ => (ENNReal.ofReal (Parisi.ST.Sm.density a y)).toReal • g y) =
      fun y => Real.exp (-(Parisi.Local.sqNorm a) / 2) * Parisi.ST.Sm.kernel g a y := by
  funext y
  rw [st_toReal_weight, smul_eq_mul]
  unfold Parisi.ST.Sm.kernel
  ring

private lemma st_shift_integrable {I : Type} [Fintype I] (q : ℝ) (g : (I → ℝ) → ℝ)
    (hg : Parisi.ST.Sm.Growth g)
    (hshift : ∀ a : I → ℝ, Parisi.ST.Sm.ShiftLaw a)
    (hker : ∀ x : I → ℝ, Integrable (Parisi.ST.Sm.kernel g x) (Parisi.iid I).toMeasure)
    (h : I → ℝ) :
    Integrable (fun y => g (q • h + y)) (Parisi.iid I).toMeasure := by
  have hmeas_tr : Measurable (fun y : I → ℝ => q • h + y) :=
    (continuous_const.add continuous_id).measurable
  have hint_map : Integrable g ((Parisi.iid I).toMeasure.map (fun y => q • h + y)) := by
    rw [hshift (q • h)]
    rw [integrable_withDensity_iff_integrable_smul' (st_weight_measurable (q • h))
      (ae_of_all _ (fun y => ENNReal.ofReal_lt_top))]
    rw [st_weighted_integrand g (q • h)]
    exact (hker (q • h)).const_mul _
  exact (integrable_map_measure hg.1.aestronglyMeasurable hmeas_tr.aemeasurable).mp hint_map

public theorem StSmTranslate : Parisi.StSmTranslateStatement := by
  unfold Parisi.StSmTranslateStatement
  intro I _ q g hg hshift hker h
  have hmeas_tr : Measurable (fun y : I → ℝ => q • h + y) :=
    (continuous_const.add continuous_id).measurable
  refine ⟨st_shift_integrable q g hg hshift hker h, ?_⟩
  calc ∫ y, g (q • h + y) ∂(Parisi.iid I).toMeasure
      = ∫ z, g z ∂((Parisi.iid I).toMeasure.map (fun y => q • h + y)) :=
        (integral_map hmeas_tr.aemeasurable hg.1.aestronglyMeasurable).symm
    _ = ∫ z, g z ∂((Parisi.iid I).toMeasure.withDensity
          (fun y => ENNReal.ofReal (Parisi.ST.Sm.density (q • h) y))) := by
        rw [hshift (q • h)]
    _ = ∫ z, (ENNReal.ofReal (Parisi.ST.Sm.density (q • h) z)).toReal • g z
          ∂(Parisi.iid I).toMeasure :=
        integral_withDensity_eq_integral_toReal_smul (st_weight_measurable (q • h))
          (ae_of_all _ (fun y => ENNReal.ofReal_lt_top)) g
    _ = ∫ z, Real.exp (-(Parisi.Local.sqNorm (q • h)) / 2) *
          Parisi.ST.Sm.kernel g (q • h) z ∂(Parisi.iid I).toMeasure := by
        rw [st_weighted_integrand g (q • h)]
    _ = Real.exp (-(Parisi.Local.sqNorm (q • h)) / 2) *
          ∫ z, Parisi.ST.Sm.kernel g (q • h) z ∂(Parisi.iid I).toMeasure :=
        integral_const_mul _ _
    _ = Parisi.ST.Sm.tilted q g h := rfl

end Parisi.SingleTransfer.Proofs
