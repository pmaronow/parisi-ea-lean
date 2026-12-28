module
public import Parisi.Stability.Statements.Probe

namespace Parisi.Stability.Proofs

private theorem card_real_pos (V : Type) [Fintype V] [Nonempty V] :
    (0 : ℝ) < (Fintype.card V : ℝ) := by
  exact_mod_cast Fintype.card_pos

private theorem mean_abs_le (V : Type) [Fintype V] [Nonempty V] (a : V → ℝ) (b : ℝ)
    (h : ∀ i, |a i| ≤ b) : |Parisi.mean a| ≤ b := by
  have hN := card_real_pos V
  unfold Parisi.mean
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc |∑ i, a i| ≤ ∑ i, |a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : V, b := Finset.sum_le_sum (fun i _ => h i)
    _ = b * (Fintype.card V : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private theorem mean_odd (V : Type) [Fintype V] (f : V → ℝ → ℝ)
    (h : ∀ i x, f i (-x) = -f i x) (x : ℝ) :
    Parisi.mean (fun i => f i (-x)) = -Parisi.mean (fun i => f i x) := by
  simp only [Parisi.mean, h, Finset.sum_neg_distrib, neg_div]

private theorem mean_sub_eq (V : Type) [Fintype V] (a b : V → ℝ) :
    Parisi.mean a - Parisi.mean b = Parisi.mean (fun i => a i - b i) := by
  simp only [Parisi.mean, sub_div, Finset.sum_sub_distrib]

private theorem mean_lip (V : Type) [Fintype V] [Nonempty V] (d : V → ℝ → ℝ)
    (hd : ∀ i, LipschitzWith 1 (d i)) :
    LipschitzWith 1 (fun x => Parisi.mean (fun i => d i x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  simp only [Real.dist_eq]
  rw [mean_sub_eq]
  apply mean_abs_le
  intro i
  have h := LipschitzWith.dist_le_mul (hd i) x y
  simpa [Real.dist_eq] using h

public theorem stabilityMeanSlope : Parisi.stabilityMeanSlopeStatement := by
  intro V _ _ d hd
  have hd' : ∀ i, (∀ x, d i (-x) = -d i x) ∧ (∀ x, |d i x| ≤ 1) ∧ LipschitzWith 1 (d i) :=
    fun i => hd i
  unfold Parisi.stabilitySlope
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact mean_odd V d (fun i => (hd' i).1) x
  · intro x
    exact mean_abs_le V (fun i => d i x) 1 (fun i => (hd' i).2.1 x)
  · exact mean_lip V d (fun i => (hd' i).2.2)

end Parisi.Stability.Proofs
