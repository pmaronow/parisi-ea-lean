module
public import Parisi.AuxLevel.Statements.Spatial

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem alShiftRule_proof (d : Dim) (L : Side) : alShiftRule d L := by
  intro M hM x v
  funext x'
  show ∑ y, M x' y * v (y + x) = ∑ y, M (x' + x) y * v y
  calc ∑ y, M x' y * v (y + x)
      = ∑ z, M (x' + x) (z + x) * v (z + x) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [hM x' z x]
    _ = ∑ z, M (x' + x) z * v z :=
        Equiv.sum_comp (Equiv.addRight x) (fun z => M (x' + x) z * v z)

public theorem ALShiftAction : Parisi.ALShiftActionStatement := by
  intro d L
  exact alShiftRule_proof d L

end Parisi.AuxLevel.Proofs
