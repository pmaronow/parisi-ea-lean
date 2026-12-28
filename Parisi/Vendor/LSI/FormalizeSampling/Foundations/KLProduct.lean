-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped NNReal ENNReal

namespace FormalizeSampling
namespace GaussianIncrement

theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_id] at this

theorem klDiv_prod_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) (μ' ν' : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] :
    klDiv (μ.prod μ') (ν.prod ν') = klDiv μ ν + klDiv μ' ν' := by
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_eq_add,
    Measure.compProd_const, Measure.compProd_const]
  congr 1
  rw [← klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodComm]
  change klDiv ((μ.prod μ').map Prod.swap) ((μ.prod ν').map Prod.swap) = _
  rw [Measure.prod_swap, Measure.prod_swap, ← Measure.compProd_const, ← Measure.compProd_const,
    klDiv_compProd_left]

theorem klDiv_pi_pi {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i) := by
  induction n with
  | zero =>
    have : Measure.pi μ = Measure.pi ν := by
      ext s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · have : s = Set.univ := Set.eq_univ_of_forall fun y => by
          rwa [Subsingleton.elim y x]
        simp [this]
    simp [this]
  | succ n ih =>
    rw [← klDiv_map_measurableEquiv _ _ (MeasurableEquiv.piFinSuccAbove α 0),
      (measurePreserving_piFinSuccAbove μ 0).map_eq,
      (measurePreserving_piFinSuccAbove ν 0).map_eq, klDiv_prod_prod, ih, Fin.sum_univ_succ]
    rfl

end GaussianIncrement
end FormalizeSampling
