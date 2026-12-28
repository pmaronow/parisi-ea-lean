module
public import Parisi.WeightedInterpolation.Statements.Insertion
public import Parisi.WeightedInterpolation.Assembly.Insertion

namespace Parisi.WeightedInterpolation.Proofs

open MeasureTheory ProbabilityTheory OAI.IsingPerceptron

private lemma abs_gaussianCross_le_sizeBound {S : Type} [Fintype S] {n : ℕ}
    (U : Factor S n) (x y : S) :
    |gaussianCross U U x y| ≤ sizeBound (gram U) := by
  have hc : gaussianCross U U x y = gram U x y := rfl
  have h1 : |gram U x y| ≤ ∑ j, |gram U x j| :=
    Finset.single_le_sum (f := fun j => |gram U x j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ y)
  have h2 : ∑ j, |gram U x j| ≤ ∑ i, ∑ j, |gram U i j| :=
    Finset.single_le_sum (f := fun i => ∑ j, |gram U i j|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ x)
  rw [hc, sizeBound]
  exact h1.trans h2

private lemma scaled_bracket_eq_row {S : Type} [Fintype S] (r : S → ℝ) (M : Matrix S S ℝ)
    (c : ℝ) (i : S) :
    c * row r M i = r i * (c * M i i - ∑ z, r z * (c * M i z)) := by
  have hsum : ∑ z, r z * (c * M i z) = c * ∑ z, r z * M i z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  unfold row
  rw [hsum]
  ring

private lemma donor_eq_scaled_row {S : Type} [Fintype S] (w : S → ℝ) (b : S → ℝ)
    {n : ℕ} (U : Factor S n) (s : ℝ) (i : S) (g : Draw n) :
    gaussianGibbs w b (fun y k => s * U y k) g i *
        (gaussianCross U (fun y k => s * U y k) i i -
          ∑ z, gaussianGibbs w b (fun y k => s * U y k) g z *
            gaussianCross U (fun y k => s * U y k) i z) =
      s * row (tilt w b U s g) (gram U) i := by
  have hT : tilt w b U s g = fun j => gaussianGibbs w b (fun y k => s * U y k) g j :=
    funext fun j => tilt_eq_ip w b U s g j
  rw [hT]
  simp only [cross_eq_scaled]
  exact (scaled_bracket_eq_row (fun j => gaussianGibbs w b (fun y k => s * U y k) g j)
    (gram U) s i).symm

public theorem CostRow : Parisi.WeightedInterpolation.CostRowStatement := by
  intro S _ w hw b n U s hs i
  rw [productLaw n]
  have hI := integrable_gaussian_covariance_insertion (toReference hw) b U s
    (fun x y => abs_gaussianCross_le_sizeBound U x y) i
  refine (hI.const_mul s⁻¹).congr (ae_of_all _ fun g => ?_)
  show s⁻¹ * (gaussianGibbs w b (fun y k => s * U y k) g i *
        (gaussianCross U (fun y k => s * U y k) i i -
          ∑ z, gaussianGibbs w b (fun y k => s * U y k) g z *
            gaussianCross U (fun y k => s * U y k) i z)) =
      row (tilt w b U s g) (gram U) i
  rw [donor_eq_scaled_row w b U s i g]
  exact inv_mul_cancel_left₀ hs.ne' _

end Parisi.WeightedInterpolation.Proofs
