module
public import Parisi.Typical.Statements.Mixture

namespace Parisi.Typical.Proofs

open MeasureTheory

public theorem TypicalTransport : Parisi.TypicalTransportStatement := by
  intro C Θ hB hK hS hB' hpar hpair hsupp f
  have := hB
  have := hS
  have := hB'
  have hpm : Measurable (parameter C) := hpar.measurable
  have hfp : Continuous (fun ν : OrderLaw => f (pair C ν)) := f.continuous.comp hpair
  have hfpm : Measurable (fun ν : OrderLaw => f (pair C ν)) := hfp.measurable
  have hae : ∀ᵐ x ∂Θ.toMeasure, x ∈ Θ.toMeasure.support := Measure.support_mem_ae
  have h1 : (∫ x, f x ∂Θ.toMeasure) = ∫ x, f (pair C (parameter C x)) ∂Θ.toMeasure := by
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hsupp x hx]
  have h2 : (∫ x, f (pair C (parameter C x)) ∂Θ.toMeasure)
      = ∫ ν, f (pair C ν) ∂(Θ.map (parameter C)).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (integral_map hpm.aemeasurable hfpm.aestronglyMeasurable).symm
  exact h1.trans h2

end Parisi.Typical.Proofs
