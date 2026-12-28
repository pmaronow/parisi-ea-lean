module
public import Parisi.StarGeometry.Statements.Walsh

namespace Parisi.StarGeometry.Proofs

open Parisi

private lemma sgCharge_slot_subset {d : Dim} {L : Side} {m : ℕ} {W : Finset (Torus d L)}
    {T : Fin m → Finset (Torus d L)} (hT : T ∈ sgMasks m W) (j : Fin m) : T j ⊆ W := by
  unfold sgMasks at hT
  exact Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hT j)

private lemma sgCharge_slot_card {d : Dim} {L : Side} {m : ℕ} {W : Finset (Torus d L)}
    {T : Fin m → Finset (Torus d L)} (hT : T ∈ sgMasks m W) (j : Fin m) :
    ((T j).card : ℝ) ≤ (W.card : ℝ) := by
  exact_mod_cast Finset.card_le_card (sgCharge_slot_subset hT j)

public theorem sgCharge : Parisi.sgChargeStatement := by
  unfold Parisi.sgChargeStatement
  intro d L m W T hT
  refine ⟨fun j => sgCharge_slot_subset hT j, ?_⟩
  have hsum : ∑ j : Fin m, ((T j).card : ℝ) ≤ ∑ _j : Fin m, (W.card : ℝ) :=
    Finset.sum_le_sum (fun j _ => sgCharge_slot_card hT j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast
  exact hsum

end Parisi.StarGeometry.Proofs
