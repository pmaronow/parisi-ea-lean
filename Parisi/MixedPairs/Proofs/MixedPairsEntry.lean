module
public import Parisi.MixedPairs.Statements.Replacement

namespace Parisi.MixedPairs.Proofs

theorem entry_continuous {X : Type} [TopologicalSpace X] (R : X → Arr) (hR : Continuous R)
    (i j : ℕ) : Continuous (fun x => (R x i j).val) :=
  continuous_subtype_val.comp ((continuous_apply j).comp ((continuous_apply i).comp hR))

theorem entry_bounded {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (R : X → Arr) (hR : Continuous R) (i j : ℕ) :
    mixedPairsBounded 1 (fun x => (R x i j).val) :=
  ⟨(entry_continuous R hR i j).measurable, fun x =>
    abs_le.mpr (Set.mem_Icc.mp (R x i j).property)⟩

public theorem MixedPairsEntry : Parisi.MixedPairsEntryStatement := by
  intro X _ _ _ R hR i j
  exact entry_bounded R hR i j

end Parisi.MixedPairs.Proofs
