module
public import Parisi.Branch.Statements.Limit

namespace Parisi.Branch.Proofs

private theorem avg_add (V : Type) [Fintype V] [Nonempty V]
    (f g : V → ℝ) :
    Parisi.mean (fun i => f i + g i) = Parisi.mean f + Parisi.mean g := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V).ne'
  unfold Parisi.mean
  rw [Finset.sum_add_distrib]
  field_simp

private theorem avg_const (V : Type) [Fintype V] [Nonempty V] (x : ℝ) :
    Parisi.mean (fun _ : V => x) = x := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V).ne'
  unfold Parisi.mean
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

public theorem BranchAverage : Parisi.BranchAverageStatement := by
  unfold Parisi.BranchAverageStatement Parisi.Branch.averages
  intro V _ _ ε c J K A B S h
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hA :
      (∑ i, ‖A i‖) ≤ ∑ i, (‖S i‖ + ε * c * J + K * ε ^ 2) :=
    Finset.sum_le_sum (fun i _ => (h i).1)
  have hB :
      (∑ i, ε * c * ‖B i‖) ≤
        ∑ i, (‖S i‖ + ‖A i‖ + K * ε ^ 2) :=
    Finset.sum_le_sum (fun i _ => (h i).2)
  have hAdiv :
      (∑ i, ‖A i‖) / (Fintype.card V : ℝ) ≤
        (∑ i, (‖S i‖ + ε * c * J + K * ε ^ 2)) /
          (Fintype.card V : ℝ) := by
    exact (div_le_div_iff_of_pos_right hn).2 hA
  have hBdiv :
      (∑ i, ε * c * ‖B i‖) / (Fintype.card V : ℝ) ≤
        (∑ i, (‖S i‖ + ‖A i‖ + K * ε ^ 2)) /
          (Fintype.card V : ℝ) := by
    exact (div_le_div_iff_of_pos_right hn).2 hB
  have hAeq :
      (∑ i, (‖S i‖ + ε * c * J + K * ε ^ 2)) /
          (Fintype.card V : ℝ) =
        Parisi.mean (fun i => ‖S i‖) + ε * c * J + K * ε ^ 2 := by
    change Parisi.mean (fun i => (‖S i‖ + ε * c * J) + K * ε ^ 2) = _
    rw [avg_add, avg_const, avg_add, avg_const]
  have hBeq :
      (∑ i, (‖S i‖ + ‖A i‖ + K * ε ^ 2)) /
          (Fintype.card V : ℝ) =
        Parisi.mean (fun i => ‖S i‖) + Parisi.mean (fun i => ‖A i‖) +
          K * ε ^ 2 := by
    change Parisi.mean (fun i => (‖S i‖ + ‖A i‖) + K * ε ^ 2) = _
    rw [avg_add, avg_const, avg_add]
  have hBpull :
      (∑ i, ε * c * ‖B i‖) / (Fintype.card V : ℝ) =
        ε * c * Parisi.mean (fun i => ‖B i‖) := by
    unfold Parisi.mean
    rw [← Finset.mul_sum]
    field_simp
  constructor
  · unfold Parisi.mean
    rw [hAeq] at hAdiv
    exact hAdiv
  · rw [hBpull, hBeq] at hBdiv
    exact hBdiv

end Parisi.Branch.Proofs
