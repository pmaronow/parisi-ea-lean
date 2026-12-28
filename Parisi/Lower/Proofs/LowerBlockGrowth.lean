module
public import Parisi.Lower.Statements.Blocks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace Parisi.Lower.Proofs

private lemma two_le_two_cosh_aux (x : ℝ) : (2 : ℝ) ≤ 2 * Real.cosh x := by
  have h1 : (1 : ℝ) ≤ Real.cosh x := Real.one_le_cosh x
  linarith

private lemma cosh_le_exp_abs_aux (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.2 (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := by
    apply Real.exp_le_exp.2
    have h3 : -x ≤ |-x| := le_abs_self (-x)
    rw [abs_neg] at h3
    exact h3
  linarith

private lemma term_le_aux {n : ℕ} (h : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    2 * Real.cosh (h + y i) ≤ 2 * Real.exp (|h| + ‖y‖) := by
  have hy : ‖y i‖ ≤ ‖y‖ := PiLp.norm_apply_le y i
  rw [Real.norm_eq_abs] at hy
  have hsum : |h + y i| ≤ |h| + ‖y‖ := by
    have hab : |h + y i| ≤ |h| + |y i| := abs_add_le h (y i)
    linarith
  have hc : Real.cosh (h + y i) ≤ Real.exp |h + y i| := cosh_le_exp_abs_aux (h + y i)
  have he : Real.exp |h + y i| ≤ Real.exp (|h| + ‖y‖) := Real.exp_le_exp.2 hsum
  linarith

private lemma sum_bounds_aux {n : ℕ} (h : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (n : ℝ) * 2 ≤ ∑ i, 2 * Real.cosh (h + y i) ∧
      ∑ i, 2 * Real.cosh (h + y i) ≤ (n : ℝ) * (2 * Real.exp (|h| + ‖y‖)) := by
  have ec : ∑ _i : Fin n, (2 : ℝ) = (n : ℝ) * 2 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ed : ∑ _i : Fin n, (2 * Real.exp (|h| + ‖y‖)) = (n : ℝ) * (2 * Real.exp (|h| + ‖y‖)) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlow : ∑ _i : Fin n, (2 : ℝ) ≤ ∑ i, 2 * Real.cosh (h + y i) :=
    Finset.sum_le_sum fun i _ => two_le_two_cosh_aux (h + y i)
  have hup : ∑ i, 2 * Real.cosh (h + y i) ≤ ∑ _i : Fin n, (2 * Real.exp (|h| + ‖y‖)) :=
    Finset.sum_le_sum fun i _ => term_le_aux h y i
  constructor
  · linarith
  · linarith

private lemma avg_bounds_aux {n : ℕ} (hn : 0 < n) (h : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    2 ≤ (∑ i, 2 * Real.cosh (h + y i)) / (n : ℝ) ∧
      (∑ i, 2 * Real.cosh (h + y i)) / (n : ℝ) ≤ 2 * Real.exp (|h| + ‖y‖) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hl, hu⟩ := sum_bounds_aux h y
  constructor
  · rw [le_div_iff₀ hn']
    linarith
  · rw [div_le_iff₀ hn']
    linarith

private lemma lowerBlockLog_continuous_aux {n : ℕ} (hn : 0 < n) (h : ℝ) :
    Continuous fun y : EuclideanSpace ℝ (Fin n) =>
      Real.log ((∑ i, 2 * Real.cosh (h + y i)) / (n : ℝ)) := by
  apply Continuous.log
  · apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    apply Continuous.mul continuous_const
    apply Real.continuous_cosh.comp
    apply Continuous.add continuous_const
    fun_prop
  · intro y
    have hpos : 0 < (∑ i, 2 * Real.cosh (h + y i)) / (n : ℝ) :=
      lt_of_lt_of_le two_pos (avg_bounds_aux hn h y).1
    exact ne_of_gt hpos

public theorem LowerBlockGrowth : Parisi.LowerBlockGrowthStatement := by
  unfold Parisi.LowerBlockGrowthStatement
  intro n hn h
  refine ⟨?_, ?_⟩
  · show Continuous fun y : EuclideanSpace ℝ (Fin n) =>
      Real.log ((∑ i, 2 * Real.cosh (h + y i)) / (n : ℝ))
    exact lowerBlockLog_continuous_aux hn h
  · intro y
    show ‖Real.log ((∑ i, 2 * Real.cosh (h + y i)) / (n : ℝ))‖ ≤ Real.log 2 + |h| + ‖y‖
    obtain ⟨hl, hu⟩ := avg_bounds_aux hn h y
    have hpos : 0 < (∑ i, 2 * Real.cosh (h + y i)) / (n : ℝ) :=
      lt_of_lt_of_le two_pos hl
    have hnonneg : 0 ≤ Real.log ((∑ i, 2 * Real.cosh (h + y i)) / (n : ℝ)) :=
      Real.log_nonneg (le_trans one_le_two hl)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have h1 : Real.log 2 ≤ Real.log ((∑ i, 2 * Real.cosh (h + y i)) / (n : ℝ)) :=
      Real.log_le_log two_pos hl
    have h2 : Real.log ((∑ i, 2 * Real.cosh (h + y i)) / (n : ℝ))
        ≤ Real.log (2 * Real.exp (|h| + ‖y‖)) :=
      Real.log_le_log hpos hu
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h2
    linarith

end Parisi.Lower.Proofs
