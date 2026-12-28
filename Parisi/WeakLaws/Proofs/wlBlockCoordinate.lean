module
public import Parisi.WeakLaws.Statements.Blocks

namespace Parisi.WeakLaws.Proofs

public theorem wlBlockCoordinate : Parisi.wlBlockCoordinateStatement := by
  intro C k i a b
  have hA : a < max a b + 1 := Nat.lt_succ_of_le (le_max_left a b)
  have hB : b < max a b + 1 := Nat.lt_succ_of_le (le_max_right a b)
  have hf : Continuous (fun R : Fin k → Parisi.Overlaps C => (R i a b).val) :=
    continuous_subtype_val.comp
      ((continuous_apply b).comp ((continuous_apply a).comp (continuous_apply i)))
  have hF : Continuous
      (fun D : Fin k → Parisi.Block C (max a b + 1) => (D i ⟨a, hA⟩ ⟨b, hB⟩).val) :=
    continuous_subtype_val.comp
      ((continuous_apply (⟨b, hB⟩ : Fin (max a b + 1))).comp
        ((continuous_apply (⟨a, hA⟩ : Fin (max a b + 1))).comp (continuous_apply i)))
  refine ⟨⟨fun R => (R i a b).val, hf⟩, ?_, fun R => rfl⟩
  unfold Parisi.wlCylinders
  exact ⟨max a b + 1, ⟨fun D => (D i ⟨a, hA⟩ ⟨b, hB⟩).val, hF⟩, fun R => rfl⟩

end Parisi.WeakLaws.Proofs
