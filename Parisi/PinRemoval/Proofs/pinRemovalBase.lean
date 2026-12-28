module
public import Parisi.PinRemoval.Statements.Cut

namespace Parisi.PinRemoval.Proofs

private theorem allTrue_mem_pinEvent {d : Parisi.Dim} {L : Parisi.Side}
    (P : Finset (Parisi.Torus d L)) :
    (fun _ : Parisi.Torus d L => true) ∈ Parisi.pinEvent P :=
  fun _ _ => rfl

private theorem fixedMass_allTrue_pos {d : Parisi.Dim} {L : Parisi.Side}
    (p : Parisi.Parameters) (P : Finset (Parisi.Torus d L))
    (z : Parisi.PinRemoval.Inputs d L) :
    0 < Parisi.PinRemoval.fixedMass p P z (fun _ => true) := by
  unfold Parisi.PinRemoval.fixedMass
  simp only [allTrue_mem_pinEvent P, ↓reduceIte]
  exact Real.exp_pos _

public theorem pinRemovalBase : Parisi.pinRemovalBaseStatement := by
  unfold Parisi.pinRemovalBaseStatement Parisi.PinRemoval.Good
  intro p d L P S z w hgood
  obtain ⟨hnn, a, ha⟩ := hgood
  constructor
  · intro u
    unfold Parisi.PinRemoval.baseMass Parisi.PinRemoval.fixedMass
    split_ifs with h
    · exact mul_nonneg (Real.exp_pos _).le (hnn u.2)
    · simp
  · refine ⟨((fun _ => true), a), ?_⟩
    unfold Parisi.PinRemoval.baseMass
    exact mul_pos (fixedMass_allTrue_pos p P z) ha

end Parisi.PinRemoval.Proofs
