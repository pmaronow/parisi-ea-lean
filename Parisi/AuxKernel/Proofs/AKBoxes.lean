module
public import Parisi.AuxKernel.Statements.Cuts

namespace Parisi.AuxKernel.Proofs

private theorem akBox_monotone (r : ℕ) : Monotone (Parisi.akBox r) := by
  intro m n hmn α hα
  have hα' : ∀ i, α i < m := hα
  show ∀ i, α i < n
  intro i
  exact lt_of_lt_of_le (hα' i) hmn

private theorem akBox_union_univ (r : ℕ) : (⋃ n, Parisi.akBox r n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro α
  rw [Set.mem_iUnion]
  refine ⟨(Finset.univ : Finset (Fin r)).sup α + 1, ?_⟩
  show ∀ i, α i < (Finset.univ : Finset (Fin r)).sup α + 1
  intro i
  have h : α i ≤ (Finset.univ : Finset (Fin r)).sup α :=
    Finset.le_sup (Finset.mem_univ i)
  omega

private theorem akBox_finite (r n : ℕ) : (Parisi.akBox r n).Finite := by
  apply (Set.finite_range (fun f : Fin r → Fin n => fun i => (f i).val)).subset
  intro α hα
  have hα' : ∀ i, α i < n := hα
  exact Set.mem_range.mpr ⟨fun i => ⟨α i, hα' i⟩, rfl⟩

public theorem AKBoxes : Parisi.AKBoxesStatement := by
  unfold Parisi.AKBoxesStatement
  intro r
  exact ⟨akBox_monotone r, akBox_union_univ r, fun n => akBox_finite r n⟩

end Parisi.AuxKernel.Proofs
