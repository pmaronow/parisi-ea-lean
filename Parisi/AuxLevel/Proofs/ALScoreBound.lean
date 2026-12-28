module
public import Parisi.AuxLevel.Statements.Derivatives

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma alsb_abs_sign_le_one (s : Bool) : |sign s| ≤ 1 := by
  unfold sign
  split_ifs <;> norm_num

private lemma alsb_levels_ne_zero (d : Dim) : (levels d : ℝ) ≠ 0 := by
  unfold levels
  positivity

private lemma alsb_mem_range_le_depth {d : Dim} {m : ℕ} (hmem : m ∈ Finset.range (levels d)) :
    m ≤ depth d := by
  have h1 := Finset.mem_range.mp hmem
  unfold levels at h1
  omega

private lemma alsb_grad_bound {p : Parameters} {d : Dim} {L : Side}
    (hP : pathFacts p d L) (m : ℕ) (hm : m ≤ depth d) (z : ALInput d L) (x : Torus d L) :
    |levelGradient p z m x| ≤ 1 := by
  unfold pathFacts at hP
  exact (hP.2.1 m hm z).2.1 x

private lemma alsb_grad_meas {p : Parameters} {d : Dim} {L : Side}
    (hR : alRegular p d L) (m : ℕ) (hm : m ≤ depth d) (x : Torus d L) :
    Measurable (fun z : ALInput d L => levelGradient p z m x) := by
  unfold alRegular at hR
  exact hR.2.1 m hm x

private lemma alsb_term_meas {p : Parameters} {d : Dim} {L : Side}
    (hR : alRegular p d L) (b m : ℕ) (hm : m ≤ depth d) (x : Torus d L) :
    Measurable (fun z : ALInput d L => if b ≤ m then levelGradient p z m x else 0) := by
  by_cases h : b ≤ m
  · simp only [h, ↓reduceIte]
    exact alsb_grad_meas hR m hm x
  · simp only [h, ↓reduceIte]
    exact measurable_const

private lemma alsb_term_bound {p : Parameters} {d : Dim} {L : Side}
    (hP : pathFacts p d L) (b m : ℕ) (hm : m ≤ depth d) (x : Torus d L) (z : ALInput d L) :
    |if b ≤ m then levelGradient p z m x else 0| ≤ 1 := by
  split_ifs
  · exact alsb_grad_bound hP m hm z x
  · norm_num

private lemma alsb_sum_bound {p : Parameters} {d : Dim} {L : Side}
    (hP : pathFacts p d L) (b : ℕ) (x : Torus d L) (z : ALInput d L) :
    |∑ m ∈ Finset.range (levels d), if b ≤ m then levelGradient p z m x else 0|
      ≤ (levels d : ℝ) := by
  calc |∑ m ∈ Finset.range (levels d), if b ≤ m then levelGradient p z m x else 0|
      ≤ ∑ m ∈ Finset.range (levels d), |if b ≤ m then levelGradient p z m x else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (levels d), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro m hmem
        exact alsb_term_bound hP b m (alsb_mem_range_le_depth hmem) x z
    _ = (levels d : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma alsb_score_meas {p : Parameters} {d : Dim} {L : Side}
    (hR : alRegular p d L) (b : ℕ) (σ : ALSpin d L) (x : Torus d L) :
    Measurable (alScore p b σ x) := by
  unfold alScore
  refine Measurable.sub ?_ ?_
  · by_cases h : b ≤ depth d
    · simp only [h, ↓reduceIte]
      exact measurable_const
    · simp only [h, ↓reduceIte]
      exact measurable_const
  · refine measurable_const.mul ?_
    exact Finset.measurable_fun_sum _
      (fun m hmem => alsb_term_meas hR b m (alsb_mem_range_le_depth hmem) x)

public theorem ALScoreBound : Parisi.ALScoreBoundStatement := by
  unfold Parisi.ALScoreBoundStatement
  intro p d L hP hR b σ x
  unfold alBounded
  have hs : 0 ≤ Real.sqrt (delta d) := Real.sqrt_nonneg _
  have hlev : (levels d : ℝ) ≠ 0 := alsb_levels_ne_zero d
  have hdiv : 0 ≤ Real.sqrt (delta d) / levels d :=
    div_nonneg hs (Nat.cast_nonneg _)
  refine ⟨alsb_score_meas hR b σ x, 2 * Real.sqrt (delta d) + 1, by linarith, ?_⟩
  intro z
  unfold alScore
  have hA : |(if b ≤ depth d then Real.sqrt (delta d) * sign (σ x) else 0)|
      ≤ Real.sqrt (delta d) := by
    split_ifs
    · rw [abs_mul, abs_of_nonneg hs]
      exact mul_le_of_le_one_right hs (alsb_abs_sign_le_one _)
    · rw [abs_zero]
      exact hs
  have hB : |Real.sqrt (delta d) / levels d *
      ∑ m ∈ Finset.range (levels d), if b ≤ m then levelGradient p z m x else 0|
      ≤ Real.sqrt (delta d) := by
    rw [abs_mul, abs_of_nonneg hdiv]
    calc Real.sqrt (delta d) / levels d *
          |∑ m ∈ Finset.range (levels d), if b ≤ m then levelGradient p z m x else 0|
        ≤ Real.sqrt (delta d) / levels d * (levels d : ℝ) :=
          mul_le_mul_of_nonneg_left (alsb_sum_bound hP b x z) hdiv
      _ = Real.sqrt (delta d) := div_mul_cancel₀ _ hlev
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  rw [abs_le]
  constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2]

end Parisi.AuxLevel.Proofs
