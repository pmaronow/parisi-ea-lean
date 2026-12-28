module
public import Parisi.Replicas.Statements.Observables

namespace Parisi.Replicas.Proofs

private lemma abs_uProd_le_one {V : Type} (σ : ℕ → Parisi.Spin V) (i j : ℕ) (x : V) :
    |Parisi.u σ i j x| ≤ 1 := by
  unfold Parisi.u
  generalize σ i x = a
  generalize σ j x = b
  cases a <;> cases b <;> norm_num [Parisi.sign]

private lemma abs_sum_uProd_le_card {V : Type} (s : Finset V) (σ : ℕ → Parisi.Spin V)
    (i j : ℕ) :
    |∑ x ∈ s, Parisi.u σ i j x| ≤ (s.card : ℝ) := by
  calc |∑ x ∈ s, Parisi.u σ i j x| ≤ ∑ x ∈ s, |Parisi.u σ i j x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ s, (1 : ℝ) := Finset.sum_le_sum fun x _ => abs_uProd_le_one σ i j x
    _ = (s.card : ℝ) := by simp

public theorem RepWindowBound : Parisi.RepWindowBoundStatement := by
  intro V A σ i j
  have hpos : (0 : ℝ) < (A.val.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr A.property
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact abs_sum_uProd_le_card A.val σ i j

end Parisi.Replicas.Proofs
