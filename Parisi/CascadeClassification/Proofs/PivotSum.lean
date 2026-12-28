module
public import Parisi.CascadeClassification.Statements.Events

namespace Parisi.CascadeClassification.Proofs

private theorem pivot_sum_reindex (n : ℕ) (hn : 2 ≤ n) (v : ℕ → ℝ) :
    ∑ j ∈ Finset.univ.erase (⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩ : Fin n), v j.val
      = ∑ j ∈ Finset.Ico 1 n, v j := by
  apply Finset.sum_bij (fun (i : Fin n) _ => i.val)
  · intro i hi
    have h0 := (Finset.mem_erase.mp hi).1
    rw [Finset.mem_Ico]
    refine ⟨?_, i.isLt⟩
    exact Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro j hj
    rw [Finset.mem_Ico] at hj
    refine ⟨⟨j, hj.2⟩, ?_, rfl⟩
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h
    have h' : j = 0 := congrArg Fin.val h
    omega
  · intro i _
    rfl

public theorem PivotSum : Parisi.CascadeClassification.PivotSumStatement := by
  unfold Parisi.CascadeClassification.PivotSumStatement
  intro n hn v c h
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pivot_sum_reindex n hn v, ← add_div] at h
  have h2 : v n * n = c + ∑ j ∈ Finset.Ico 1 n, v j := (eq_div_iff hn0).mp h
  linear_combination h2

end Parisi.CascadeClassification.Proofs
