module
public import Parisi.AuxPath.Statements.Response

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma sign_mul_sign_pm (a b : Bool) :
    Parisi.sign a * Parisi.sign b = 1 ∨ Parisi.sign a * Parisi.sign b = -1 := by
  cases a <;> cases b <;> simp [Parisi.sign]

private lemma two_exp_eq (s t : ℝ) (hs : s = 1 ∨ s = -1) :
    2 * Real.exp (t * s) = (1 + s) * Real.exp t + (1 - s) * Real.exp (-t) := by
  rcases hs with rfl | rfl
  · rw [mul_one]
    ring
  · rw [mul_neg_one]
    ring

private lemma partition_pos {V : Type} [Fintype V] [DecidableEq V] (H : Parisi.Spin V → ℝ) :
    0 < Parisi.partition H := by
  unfold Parisi.partition
  exact Finset.sum_pos (fun σ _ => Real.exp_pos _) ⟨fun _ => true, Finset.mem_univ _⟩

private lemma pairMean_mul_partition {V : Type} [Fintype V] [DecidableEq V]
    (H : Parisi.Spin V → ℝ) (x y : V) (G : Law (Parisi.Spin V))
    (hG : ∀ σ, G.toMeasure.real {σ} = Real.exp (H σ) / Parisi.partition H) :
    Parisi.AuxPath.pairMean x y G * Parisi.partition H =
      ∑ σ, Real.exp (H σ) * (Parisi.sign (σ x) * Parisi.sign (σ y)) := by
  have hint : Integrable (fun σ : Parisi.Spin V => Parisi.sign (σ x) * Parisi.sign (σ y))
      G.toMeasure := Integrable.of_finite
  unfold Parisi.AuxPath.pairMean
  rw [integral_fintype hint]
  have hZpos := partition_pos H
  have hZne : Parisi.partition H ≠ 0 := hZpos.ne'
  simp only [smul_eq_mul, hG]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  field_simp

private lemma two_partition_eq {V : Type} [Fintype V] [DecidableEq V]
    (H : Parisi.Spin V → ℝ) (x y : V) (t : ℝ) :
    2 * Parisi.partition (fun σ => H σ + t * (Parisi.sign (σ x) * Parisi.sign (σ y))) =
      (Parisi.partition H + ∑ σ, Real.exp (H σ) * (Parisi.sign (σ x) * Parisi.sign (σ y)))
          * Real.exp t +
        (Parisi.partition H - ∑ σ, Real.exp (H σ) * (Parisi.sign (σ x) * Parisi.sign (σ y)))
          * Real.exp (-t) := by
  have hA : ∑ σ, Real.exp (H σ) * (1 + Parisi.sign (σ x) * Parisi.sign (σ y)) =
      Parisi.partition H + ∑ σ, Real.exp (H σ) * (Parisi.sign (σ x) * Parisi.sign (σ y)) := by
    unfold Parisi.partition
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
  have hB : ∑ σ, Real.exp (H σ) * (1 - Parisi.sign (σ x) * Parisi.sign (σ y)) =
      Parisi.partition H - ∑ σ, Real.exp (H σ) * (Parisi.sign (σ x) * Parisi.sign (σ y)) := by
    unfold Parisi.partition
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  have hC : ∑ σ, Real.exp (H σ) * ((1 + Parisi.sign (σ x) * Parisi.sign (σ y)) * Real.exp t +
        (1 - Parisi.sign (σ x) * Parisi.sign (σ y)) * Real.exp (-t)) =
      (∑ σ, Real.exp (H σ) * (1 + Parisi.sign (σ x) * Parisi.sign (σ y))) * Real.exp t +
        (∑ σ, Real.exp (H σ) * (1 - Parisi.sign (σ x) * Parisi.sign (σ y))) * Real.exp (-t) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  have hT : ∑ σ, 2 * (Real.exp (H σ) * Real.exp (t * (Parisi.sign (σ x) * Parisi.sign (σ y)))) =
      ∑ σ, Real.exp (H σ) * ((1 + Parisi.sign (σ x) * Parisi.sign (σ y)) * Real.exp t +
        (1 - Parisi.sign (σ x) * Parisi.sign (σ y)) * Real.exp (-t)) := by
    apply Finset.sum_congr rfl
    intro σ _
    have hp := two_exp_eq (Parisi.sign (σ x) * Parisi.sign (σ y)) t (sign_mul_sign_pm (σ x) (σ y))
    linear_combination Real.exp (H σ) * hp
  have hP : Parisi.partition (fun σ => H σ + t * (Parisi.sign (σ x) * Parisi.sign (σ y))) =
      ∑ σ, Real.exp (H σ) * Real.exp (t * (Parisi.sign (σ x) * Parisi.sign (σ y))) := by
    simp only [Parisi.partition, Real.exp_add]
  rw [hP, Finset.mul_sum, hT, hC, hA, hB]

public theorem auxPathRespSplit : Parisi.auxPathRespSplitStatement := by
  intro V _ _ H x y G hG
  have hZpos := partition_pos H
  refine ⟨Parisi.partition H / 2, div_pos hZpos two_pos, fun t => ?_⟩
  have hP : Parisi.partition (fun σ => H σ + t * (Parisi.sign (σ x) * Parisi.sign (σ y))) =
      ∑ σ, Real.exp (H σ) * Real.exp (t * (Parisi.sign (σ x) * Parisi.sign (σ y))) := by
    simp only [Parisi.partition, Real.exp_add]
  have E1 := two_partition_eq H x y t
  have hmZ := pairMean_mul_partition H x y G hG
  rw [hP] at E1 ⊢
  unfold Parisi.AuxPath.pairDen
  linear_combination (1 / 2 : ℝ) * E1
    - ((Real.exp t - Real.exp (-t)) / 2) * hmZ

end Parisi.AuxPath.Proofs
