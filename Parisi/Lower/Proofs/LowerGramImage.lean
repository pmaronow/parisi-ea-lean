module
public import Parisi.Lower.Statements.Topology

namespace Parisi.Lower.Proofs

private theorem gram_of_values {C : ℝ} (f : Parisi.Arr → Parisi.Overlaps C)
    (hval : ∀ (R : Parisi.Arr) (i j : ℕ), (f R i j).val = (R i j).val)
    (R : Parisi.Arr) (h : Parisi.Gram R) : Parisi.Gram (f R) := by
  unfold Parisi.Gram at h ⊢
  obtain ⟨hsym, hpsd⟩ := h
  refine ⟨fun i j => Subtype.ext ?_, fun n a => ?_⟩
  · rw [hval, hval, hsym i j]
  · simp only [hval]
    exact hpsd n a

public theorem LowerGramImage : Parisi.LowerGramImageStatement := by
  intro C P hmeas hval hclosed hae
  have hset : MeasurableSet {R : Parisi.Overlaps C.val | Parisi.Gram R} :=
    hclosed.measurableSet
  rw [MeasureTheory.ProbabilityMeasure.toMeasure_map]
  refine (MeasureTheory.ae_map_iff hmeas.aemeasurable hset).2 ?_
  exact hae.mono fun R hR => gram_of_values (Parisi.Local.enclose C) hval R hR

end Parisi.Lower.Proofs
