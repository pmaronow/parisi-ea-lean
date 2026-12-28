module
public import Parisi.Factor.Statements.Law
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

namespace Parisi.Factor.Proofs

open MeasureTheory ProbabilityTheory

public theorem faKernel : Parisi.faKernelStatement := by
  intro V _ _ p K hreal hrep

  have hmeas : Measurable (fun z : Parisi.Noise V =>
      (Parisi.replicas ((Parisi.profileKernel p K).realized z)).toMeasure) :=
    measurable_subtype_coe.comp (hrep.comp hreal)

  let κ : Kernel (Parisi.Noise V) (ℕ → Parisi.Spin V) :=
    ⟨fun z => (Parisi.replicas ((Parisi.profileKernel p K).realized z)).toMeasure, hmeas⟩
  have hκ : IsMarkovKernel κ :=
    ⟨fun z => inferInstanceAs (IsProbabilityMeasure
      (Parisi.replicas ((Parisi.profileKernel p K).realized z)).toMeasure)⟩

  let μ : Measure (Parisi.Noise V) := (Parisi.iid (Parisi.Features V)).toMeasure
  have hμ : IsProbabilityMeasure μ := (Parisi.iid (Parisi.Features V)).prop
  let Q : Parisi.Law (Parisi.FaSample V) := (μ ⊗ₘ κ).toProbabilityMeasure
  refine ⟨Q, ⟨hreal, hrep, κ, hκ, fun z => rfl, rfl⟩, ?_⟩
  exact ⟨measurable_fst, Measure.fst_compProd μ κ⟩

end Parisi.Factor.Proofs
