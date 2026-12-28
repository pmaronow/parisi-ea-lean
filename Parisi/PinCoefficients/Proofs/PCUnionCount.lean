module
public import Parisi.PinCoefficients.Statements.Basic

namespace Parisi.PinCoefficients.Proofs

open scoped Classical in
private theorem incident_subset_biUnion_aux {d : Parisi.Dim} {L : Parisi.Side}
    (B : Finset (Parisi.Torus d L)) :
    Parisi.Spatial.incident B ⊆ B.biUnion (fun x => Parisi.Spatial.incident {x}) := by
  intro c hc
  unfold Parisi.Spatial.incident at hc
  rw [Finset.mem_filter] at hc
  obtain ⟨-, hc⟩ := hc
  rcases c with x | e
  · exact False.elim hc
  · obtain ⟨hpos, y, hyB, hye⟩ := hc
    rw [Finset.mem_biUnion]
    refine ⟨y, hyB, ?_⟩
    unfold Parisi.Spatial.incident
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, And.intro hpos ⟨y, Finset.mem_singleton_self y, hye⟩⟩

public theorem PCUnionCount : Parisi.PCUnionCountStatement := by
  unfold Parisi.PCUnionCountStatement
  intro d L hx B
  calc (Parisi.Spatial.incident B).card
      ≤ (B.biUnion (fun x => Parisi.Spatial.incident {x})).card :=
        Finset.card_le_card (incident_subset_biUnion_aux B)
    _ ≤ ∑ x ∈ B, (Parisi.Spatial.incident {x}).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ B, 2 * d.val := Finset.sum_le_sum fun x _ => hx x
    _ = B.card * (2 * d.val) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * d.val * B.card := Nat.mul_comm _ _

end Parisi.PinCoefficients.Proofs
