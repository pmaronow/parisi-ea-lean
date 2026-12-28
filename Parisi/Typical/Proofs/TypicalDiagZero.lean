module
public import Parisi.Typical.Statements.Geometry

namespace Parisi.Typical.Proofs

open MeasureTheory Filter

private lemma diagCoord_measurable (c : ℝ) (a : ℕ) :
    Measurable (fun R : Parisi.Overlaps c => (R a a).val) :=
  measurable_subtype_coe.comp ((measurable_pi_apply a).comp (measurable_pi_apply a))

private lemma diagDefect_measurable (c : ℝ) (a : ℕ) :
    Measurable (fun R : Parisi.Overlaps c => |(R a a).val - 1|) :=
  continuous_abs.measurable.comp ((diagCoord_measurable c a).sub_const 1)

private lemma diagDefect_bound (c : ℝ) (a : ℕ) (R : Parisi.Overlaps c) :
    ‖|(R a a).val - 1|‖ ≤ |c| + 1 := by
  obtain ⟨hlo, hhi⟩ := (R a a).property
  have hc1 : c ≤ |c| := le_abs_self c
  have hc2 : -|c| ≤ c := neg_abs_le c
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  constructor <;> linarith

private lemma diagDefect_integrable (c : ℝ) (a : ℕ) (P : Parisi.Law (Parisi.Overlaps c)) :
    Integrable (fun R : Parisi.Overlaps c => |(R a a).val - 1|) P.toMeasure :=
  Integrable.of_bound (diagDefect_measurable c a).aestronglyMeasurable (|c| + 1)
    (Filter.Eventually.of_forall fun R => diagDefect_bound c a R)

private lemma diagCoord_ae_one (c : ℝ) (a : ℕ) (P : Parisi.Law (Parisi.Overlaps c))
    (h0 : Parisi.Typical.diagLoss a P = 0) :
    ∀ᵐ R ∂P.toMeasure, (R a a).val = 1 := by
  have hint := diagDefect_integrable c a P
  have h0' : ∫ R, |(R a a).val - 1| ∂P.toMeasure = 0 := h0
  have hfae := (integral_eq_zero_iff_of_nonneg (fun R => abs_nonneg _) hint).1 h0'
  filter_upwards [hfae] with R hR
  have hR' : |(R a a).val - 1| = 0 := hR
  exact sub_eq_zero.1 (abs_eq_zero.1 hR')

public theorem TypicalDiagZero : Parisi.TypicalDiagZeroStatement := by
  unfold Parisi.TypicalDiagZeroStatement
  intro c P hzero
  exact ae_all_iff.2 fun a => diagCoord_ae_one c a P (hzero a)

end Parisi.Typical.Proofs
