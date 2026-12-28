module
public import Parisi.Typical.Statements.Geometry

namespace Parisi.Typical.Proofs

open MeasureTheory Filter

private lemma gram_shrink_of_entries {C : ℝ} {R : Overlaps C}
    (hGR : Gram R) (hid : ∀ i j, (Parisi.Typical.shrink R i j).val = (R i j).val) :
    Gram (Parisi.Typical.shrink R) := by
  unfold Gram at hGR ⊢
  obtain ⟨hs, hp⟩ := hGR
  refine ⟨fun i j => Subtype.ext ?_, fun n a => ?_⟩
  · rw [hid i j, hid j i, hs i j]
  · simp only [hid]
    exact hp n a

private lemma isClosed_unit_diag :
    IsClosed {R : Arr | ∀ a : ℕ, (R a a).val = 1} := by
  have hset : {R : Arr | ∀ a : ℕ, (R a a).val = 1} =
      ⋂ a : ℕ, {R : Arr | (R a a).val = 1} := by
    ext R
    simp
  rw [hset]
  exact isClosed_iInter fun a =>
    isClosed_eq
      (continuous_subtype_val.comp ((continuous_apply a).comp (continuous_apply a)))
      continuous_const

public theorem TypicalReducedGram : Parisi.TypicalReducedGramStatement := by
  intro C P hU hb hcont hclosed hid
  obtain ⟨⟨hG, -⟩, hD⟩ := hU
  have hb' : ∀ᵐ R ∂P.toMeasure, ∀ i j, (R i j).val ∈ Set.Icc (-1 : ℝ) 1 := hb
  have hmeas : AEMeasurable (Parisi.Typical.shrink (c := C.val)) P.toMeasure :=
    hcont.measurable.aemeasurable
  have hmap : (Parisi.Typical.reduced P).toMeasure =
      P.toMeasure.map (Parisi.Typical.shrink (c := C.val)) :=
    ProbabilityMeasure.toMeasure_map P
  have hGramSet : MeasurableSet {R : Arr | Gram R} := hclosed.measurableSet
  have hDiagSet : MeasurableSet {R : Arr | ∀ a : ℕ, (R a a).val = 1} :=
    isClosed_unit_diag.measurableSet
  constructor
  · rw [hmap]
    apply (ae_map_iff hmeas hGramSet).2
    filter_upwards [hG, hb'] with R hGR hbR
    exact gram_shrink_of_entries hGR (hid R hbR)
  · rw [hmap]
    apply (ae_map_iff hmeas hDiagSet).2
    filter_upwards [hD, hb'] with R hDR hbR
    simp only [hid R hbR]
    exact hDR

end Parisi.Typical.Proofs
