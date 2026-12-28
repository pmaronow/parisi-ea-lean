module
public import Parisi.RetentionIdentity.Statements.Endpoints
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace Parisi.RetentionIdentity.Proofs

open MeasureTheory Set

public theorem riBoundedDerivative : Parisi.riBoundedDerivativeStatement := by
  intro F g hF hbd
  obtain ⟨C, hC⟩ := hbd

  have hderiv : ∀ a ∈ Ioo (0 : ℝ) 1, deriv F a = g a := fun a ha => (hF a ha).deriv

  have hmeas : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (aestronglyMeasurable_deriv F (volume.restrict (Ioo (0 : ℝ) 1))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    exact hderiv a ha

  have hlen : volume (Ioo (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hconst : IntegrableOn (fun _ : ℝ => C) (Ioo (0 : ℝ) 1) := integrableOn_const hlen
  refine Integrable.mono' hconst hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  rw [Real.norm_eq_abs]
  exact hC a ha

end Parisi.RetentionIdentity.Proofs
