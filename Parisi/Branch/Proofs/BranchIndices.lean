module
public import Parisi.Branch.Statements.Link

namespace Parisi.Branch.Proofs

private lemma pad_init {V : Type} {n : ℕ} (u : Fin (n+1) → Parisi.Spin V) (j : Fin n) :
    Parisi.Branch.pad u (j : ℕ) = Fin.init u j := by
  have h : (j : ℕ) < n + 1 := Nat.lt_succ_of_lt j.isLt
  show (if hj : (j : ℕ) < n + 1 then u ⟨j, hj⟩ else Parisi.Local.allPlus V) = u (Fin.castSucc j)
  simp only [h, ↓reduceDIte]
  rfl

private lemma tail_eq_range {X : Type} (M : X → ℝ) {n : ℕ} (p : ℕ → X) (u : Fin n → X)
    (hp : ∀ j : Fin n, p (j : ℕ) = u j) :
    Parisi.Branch.tail M u =
      ∑ k ∈ Finset.range n, (if k = 0 then (0 : ℝ) else M (p k)) := by
  unfold Parisi.Branch.tail Parisi.Branch.other
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => if k = 0 then (0 : ℝ) else M (p k)) n]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hp j]

private lemma sum_Ico_eq_range {X : Type} (M : X → ℝ) {n : ℕ} (p : ℕ → X) :
    ∑ j ∈ Finset.Ico 1 n, M (p j) =
      ∑ k ∈ Finset.range n, (if k = 0 then (0 : ℝ) else M (p k)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ n by omega)]
    have h0 : ∑ k ∈ Finset.range 1, (if k = 0 then (0 : ℝ) else M (p k)) = 0 := by
      simp
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by
      rw [Finset.mem_Ico] at hk
      omega
    simp [hk0]

public theorem BranchIndices : Parisi.BranchIndicesStatement := by
  unfold Parisi.BranchIndicesStatement
  intro n x u g
  rw [tail_eq_range (x.M g) (Parisi.Branch.pad u) (Fin.init u) (pad_init u)]
  exact sum_Ico_eq_range (x.M g) (Parisi.Branch.pad u)

end Parisi.Branch.Proofs
