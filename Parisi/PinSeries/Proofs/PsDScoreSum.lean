module
public import Parisi.PinSeries.Statements.Derivatives

namespace Parisi.PinSeries.Proofs

private lemma psd_sum_range_cast (n : ℕ) :
    ∑ b ∈ Finset.range n, (b:ℝ) = (n:ℝ) * ((n:ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma psd_tri_bound (n : ℕ) (P : ℕ → ℕ → ℝ) (h : ∀ a b, |P a b| ≤ 4) :
    |∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, P a b| ≤ 2 * (n:ℝ) * ((n:ℝ) - 1) := by
  have h1 : |∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, P a b|
      ≤ ∑ b ∈ Finset.range n, |∑ a ∈ Finset.range b, P a b| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∀ b ∈ Finset.range n, |∑ a ∈ Finset.range b, P a b| ≤ (b:ℝ) * 4 := by
    intro b _
    calc |∑ a ∈ Finset.range b, P a b| ≤ ∑ a ∈ Finset.range b, |P a b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.range b, (4:ℝ) := Finset.sum_le_sum fun a _ => h a b
      _ = (b:ℝ) * 4 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h3 : ∑ b ∈ Finset.range n, |∑ a ∈ Finset.range b, P a b|
      ≤ ∑ b ∈ Finset.range n, (b:ℝ) * 4 := Finset.sum_le_sum h2
  have h4 : ∑ b ∈ Finset.range n, (b:ℝ) * 4 = (∑ b ∈ Finset.range n, (b:ℝ)) * 4 := by
    rw [Finset.sum_mul]
  have h5 := psd_sum_range_cast n
  linarith

private lemma psd_single_bound (n : ℕ) (P : ℕ → ℝ) (h : ∀ a, |P a| ≤ 4) :
    |∑ a ∈ Finset.range n, P a| ≤ 4 * (n:ℝ) := by
  calc |∑ a ∈ Finset.range n, P a| ≤ ∑ a ∈ Finset.range n, |P a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.range n, (4:ℝ) := Finset.sum_le_sum fun a _ => h a
    _ = 4 * (n:ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma psd_choose_succ (n : ℕ) :
    (((n+1).choose 2 : ℕ) : ℝ) = ((n:ℝ) + 1) * (n:ℝ) / 2 := by
  rw [Nat.cast_choose_two]
  push_cast
  ring

public theorem PsDScoreSum : Parisi.PsDScoreSumStatement := by
  intro _d _L x s σ n h
  show |(∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, Parisi.Spatial.pairScore x s σ a b)
      - (n:ℝ) * (∑ a ∈ Finset.range n, Parisi.Spatial.pairScore x s σ a n)
      + (((n+1).choose 2 : ℕ) : ℝ) * Parisi.Spatial.pairScore x s σ n (n+1)|
      ≤ 8 * (n:ℝ)^2
  have hA := psd_tri_bound n (fun a b => Parisi.Spatial.pairScore x s σ a b) h
  have hT := psd_single_bound n (fun a => Parisi.Spatial.pairScore x s σ a n)
    (fun a => h a n)
  have hP := h n (n+1)
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  rw [psd_choose_succ n]
  have hc0 : (0:ℝ) ≤ ((n:ℝ) + 1) * (n:ℝ) / 2 := by positivity
  have hB1 : |((n:ℝ) + 1) * (n:ℝ) / 2 * Parisi.Spatial.pairScore x s σ n (n+1)|
      ≤ ((n:ℝ) + 1) * (n:ℝ) / 2 * 4 := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left hP hc0
  have hB2 : |(n:ℝ) * (∑ a ∈ Finset.range n, Parisi.Spatial.pairScore x s σ a n)|
      ≤ (n:ℝ) * (4 * (n:ℝ)) := by
    rw [abs_mul, abs_of_nonneg hn0]
    exact mul_le_mul_of_nonneg_left hT hn0
  have hA' := abs_le.mp hA
  have hB1' := abs_le.mp hB1
  have hB2' := abs_le.mp hB2
  apply abs_le.mpr
  constructor <;> nlinarith [hA'.1, hA'.2, hB1'.1, hB1'.2, hB2'.1, hB2'.2]

end Parisi.PinSeries.Proofs
