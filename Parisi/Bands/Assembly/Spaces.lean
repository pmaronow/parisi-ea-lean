module

public import Parisi.Bands.Statements.Spaces

@[expose] public section
open MeasureTheory Set
namespace Parisi

theorem bandsNested_of_weakLaws : BandsNestedStatement := by
  intro hw
  have : BorelSpace (Law Signed) := (hw.1 Signed).1
  refine ⟨(hw.1 (Law Signed)).1, ?_⟩
  intro k
  exact ⟨inferInstance, inferInstance, (hw.1 (Fin k → Law Signed)).1⟩

theorem bandsTupleSpace_of_nested (hn : BandsNestedStatement) : BandsTupleSpaceStatement := by
  intro hw k
  have h := (hn hw).2 k
  exact ⟨h.1, h.2.1⟩

theorem bandsRepeat_of_maps (hs : BandsSampleMapsStatement) : BandsRepeatStatement := by
  intro hr V _ A P
  have hF := (hs hr V 2 (fun _ => A)).2.2
  refine ⟨hF, ?_⟩
  intro O hO
  have he : MeasurableSet {z : Fin 2 → Law Signed | z 0 ∈ O ∧ z 1 ∈ O} :=
    (hO.preimage (measurable_pi_apply (0 : Fin 2))).inter
      (hO.preimage (measurable_pi_apply (1 : Fin 2)))
  unfold conditionalJoint
  rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply hF he]
  simp only [Set.preimage_ofPred_eq, and_self]

theorem bandsEmpty : BandsEmptyStatement := by
  intro k j f M
  unfold evalProduct
  exact Finset.prod_of_isEmpty _

end Parisi
