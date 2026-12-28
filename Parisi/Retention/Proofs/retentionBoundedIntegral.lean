module
public import Parisi.Retention.Statements.Integration
public import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Parisi.Retention.Proofs

open MeasureTheory Set

public theorem retentionBoundedIntegral : Parisi.retentionBoundedIntegralStatement := by
  unfold Parisi.retentionBoundedIntegralStatement
  intro f B hf hb
  have hvol : volume (Ioo (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hconst : IntegrableOn (fun _ : ℝ => B) (Ioo (0 : ℝ) 1) :=
    integrableOn_const hvol
  have hint : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    refine Integrable.mono' hconst hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with α hα
    rw [Real.norm_eq_abs, abs_of_nonneg (hb α hα).1]
    exact (hb α hα).2
  refine ⟨hint, setIntegral_nonneg measurableSet_Ioo ?_⟩
  intro α hα
  exact (hb α hα).1

end Parisi.Retention.Proofs
