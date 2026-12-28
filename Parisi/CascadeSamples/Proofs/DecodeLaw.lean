module
public import Parisi.CascadeSamples.Statements.Sampling

namespace Parisi.CascadeSamples.Proofs

open MeasureTheory Parisi.Cascade

private lemma measurable_label_symm (r : ℕ) : Measurable (label r).symm :=
  measurable_of_countable _

private lemma preimage_label_symm_singleton (r : ℕ) (α : Branches r) :
    (label r).symm ⁻¹' {α} = {label r α} := by
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact Equiv.symm_apply_eq (label r)

public theorem DecodeLaw : Parisi.CascadeSamples.DecodeLawStatement := by
  unfold Parisi.CascadeSamples.DecodeLawStatement
  intro r T w h
  refine ⟨measurable_label_symm r, ?_⟩
  refine Measure.ext_of_singleton fun α => ?_
  rw [Measure.map_apply (measurable_label_symm r) (measurableSet_singleton α),
    preimage_label_symm_singleton]
  exact h α

end Parisi.CascadeSamples.Proofs
