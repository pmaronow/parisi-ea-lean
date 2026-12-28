module
public import Parisi.PinCoefficients.Statements.Expansion

namespace Parisi.PinCoefficients.Proofs

private theorem witness_le_sum {α : Type} [DecidableEq α] (B : Finset α)
    (S : {A : Finset α // A ⊆ B ∧ A.Nonempty}) :
    1 ≤ ∑ x : B, (if x.val ∈ S.val then 1 else 0) := by
  obtain ⟨a, ha⟩ := S.property.2
  have hB : a ∈ B := S.property.1 ha
  have h := Finset.single_le_sum (f := fun x : B => if x.val ∈ S.val then 1 else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨a, hB⟩ : B))
  simpa [ha] using h

private theorem indicator_sum_le {α : Type} [DecidableEq α] (j : ℕ)
    (T : Fin j → Finset α) (x : α) :
    ∑ l : Fin j, (if x ∈ T l then 1 else 0) ≤ j := by
  calc ∑ l : Fin j, (if x ∈ T l then 1 else 0)
      ≤ ∑ _l : Fin j, 1 := Finset.sum_le_sum (fun l _ => by split_ifs <;> omega)
    _ = j := by simp

public theorem PCExpDegree : Parisi.PCExpDegreeStatement := by
  intro d L B j A D
  refine ⟨?_, ?_⟩
  ·
    have hw : ∀ l : Fin j, 1 ≤ ∑ x : B, (if x.val ∈ (D l).val then 1 else 0) :=
      fun l => witness_le_sum B (D l)
    have hsum : j ≤ ∑ l : Fin j, ∑ x : B, (if x.val ∈ (D l).val then 1 else 0) := by
      calc j = ∑ _l : Fin j, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun l _ => hw l)
    rw [Finset.sum_comm] at hsum
    simp only [Parisi.PC.expIdx]
    rw [Finset.sum_add_distrib]
    exact le_trans hsum (Nat.le_add_left _ _)
  ·
    intro x
    simp only [Parisi.PC.expIdx]
    have h1 : (if x.val ∈ A then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h2 : ∑ l : Fin j, (if x.val ∈ (D l).val then 1 else 0) ≤ j :=
      indicator_sum_le j (fun l => (D l).val) x.val
    omega

end Parisi.PinCoefficients.Proofs
