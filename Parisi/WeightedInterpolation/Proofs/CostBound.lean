module
public import Parisi.WeightedInterpolation.Statements.Finite

namespace Parisi.WeightedInterpolation.Proofs

open Parisi.WeightedInterpolation

private lemma abs_entry_le_sizeBound {S : Type} [Fintype S] (M : Matrix S S ℝ) (i j : S) :
    |M i j| ≤ sizeBound M := by
  unfold sizeBound
  have h1 : |M i j| ≤ ∑ j', |M i j'| :=
    Finset.single_le_sum (f := fun j' => |M i j'|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j', |M i j'| ≤ ∑ i', ∑ j', |M i' j'| :=
    Finset.single_le_sum (f := fun i' => ∑ j', |M i' j'|)
      (fun k _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
  exact h1.trans h2

private lemma abs_wsum_le_of_bound {S : Type} [Fintype S] (r v : S → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) (T : ℝ) (hv : ∀ i, |v i| ≤ T) :
    |∑ i, r i * v i| ≤ T := by
  calc |∑ i, r i * v i| ≤ ∑ i, |r i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, r i * |v i| := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hr i)]
    _ ≤ ∑ i, r i * T :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv i) (hr i))
    _ = T := by rw [← Finset.sum_mul, hs, one_mul]

private lemma abs_row_bracket_le {S : Type} [Fintype S] (r : S → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) (M : Matrix S S ℝ) (i : S) :
    |M i i - ∑ j, r j * M i j| ≤ 2 * sizeBound M := by
  have hdiag : |M i i| ≤ sizeBound M := abs_entry_le_sizeBound M i i
  have hsum : |∑ j, r j * M i j| ≤ sizeBound M :=
    abs_wsum_le_of_bound r (fun j => M i j) hr hs (sizeBound M)
      (fun j => abs_entry_le_sizeBound M i j)
  have ha := abs_le.mp hdiag
  have hb := abs_le.mp hsum
  exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

public theorem CostBound : Parisi.WeightedInterpolation.CostBoundStatement := by
  unfold Parisi.WeightedInterpolation.CostBoundStatement
  intro S _ r hr hs M
  unfold Parisi.WeightedInterpolation.cost Parisi.WeightedInterpolation.row
  exact abs_wsum_le_of_bound r (fun i => M i i - ∑ j, r j * M i j) hr hs (2 * sizeBound M)
    (fun i => abs_row_bracket_le r hr hs M i)

end Parisi.WeightedInterpolation.Proofs
