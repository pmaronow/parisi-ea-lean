module
public import Parisi.Branch.Statements.Limit

namespace Parisi.Branch.Proofs

private theorem mean_cap_aux (V : Type) [Fintype V] [Nonempty V] (f g : V → ℂ) (r : ℝ)
    (h : ∀ i, ‖f i‖ ≤ ‖g i‖ / 2 + r) :
    Parisi.mean (fun i => ‖f i‖) ≤ Parisi.mean (fun i => ‖g i‖) / 2 + r := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum : (∑ i, ‖f i‖) ≤ ∑ i, (‖g i‖ / 2 + r) :=
    Finset.sum_le_sum (fun i _ => h i)
  have hdiv : (∑ i, ‖f i‖) / (Fintype.card V : ℝ) ≤
      (∑ i, (‖g i‖ / 2 + r)) / (Fintype.card V : ℝ) := by
    gcongr
  have heq : (∑ i, (‖g i‖ / 2 + r)) / (Fintype.card V : ℝ) =
      (∑ i, ‖g i‖) / (Fintype.card V : ℝ) / 2 + r := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_div]
    field_simp
  unfold Parisi.mean
  rw [heq] at hdiv
  exact hdiv

public theorem BranchMeanCap : Parisi.BranchMeanCapStatement := by
  intro V _ _ f g r h
  exact mean_cap_aux V f g r h

end Parisi.Branch.Proofs
