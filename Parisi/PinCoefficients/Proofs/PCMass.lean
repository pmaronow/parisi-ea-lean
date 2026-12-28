module
public import Parisi.PinCoefficients.Statements.Selector

namespace Parisi.PinCoefficients.Proofs

open scoped Classical

private lemma abs_weight_eq (j v : ℕ) : |PC.weight j v| = (j.choose v : ℝ) := by
  unfold PC.weight
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]

private lemma sum_abs_weight (j : ℕ) :
    ∑ v ∈ Finset.range (j + 1), |PC.weight j v| = (2:ℝ) ^ j := by
  simp only [abs_weight_eq]
  exact_mod_cast Nat.sum_range_choose j

public theorem PCMass : Parisi.PCMassStatement := by
  intro ι _ α
  calc (∑ ν ∈ PC.grid α, |∏ x, PC.weight (α x) (ν x)|)
      = ∑ ν ∈ PC.grid α, ∏ x, |PC.weight (α x) (ν x)| := by
        simp only [Finset.abs_prod]
    _ = ∏ x, ∑ v ∈ Finset.range (α x + 1), |PC.weight (α x) v| :=
        (Finset.prod_univ_sum (fun x => Finset.range (α x + 1))
          (fun x v => |PC.weight (α x) v|)).symm
    _ = ∏ x, (2:ℝ) ^ (α x) :=
        Finset.prod_congr rfl (fun x _ => sum_abs_weight (α x))
    _ = (2:ℝ) ^ (∑ x, α x) :=
        Finset.prod_pow_eq_pow_sum _ _ _

end Parisi.PinCoefficients.Proofs
