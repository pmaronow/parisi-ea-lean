module
public import Parisi.SiteSwap.Statements.Score

namespace Parisi.SiteSwap.Proofs

private theorem abs_sum_le_two_mul_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, |f i| ≤ 2 * g i) :
    |∑ i ∈ s, f i| ≤ 2 * ∑ i ∈ s, g i := by
  calc
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, 2 * g i := Finset.sum_le_sum h
    _ = 2 * ∑ i ∈ s, g i := by rw [Finset.mul_sum]

public theorem siteSwapTriangle : Parisi.siteSwapTriangleStatement := by
  intro P W hPW
  have hT :
      |∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, P a b| ≤
        2 * ∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, W a b := by
    exact abs_sum_le_two_mul_sum _ _ _ (fun b _ =>
      abs_sum_le_two_mul_sum _ _ _ (fun a _ => hPW a b))
  have hS :
      |∑ a ∈ Finset.range 4, P a 4| ≤ 2 * ∑ a ∈ Finset.range 4, W a 4 := by
    exact abs_sum_le_two_mul_sum _ _ _ (fun a _ => hPW a 4)
  have hP : |P 4 (4 + 1)| ≤ 2 * W 4 (4 + 1) := hPW _ _
  have hA : (0 : ℝ) ≤ ((4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ (((4 : ℕ) + 1).choose 2 : ℕ) := Nat.cast_nonneg _
  have h2 :
      ((4 : ℕ) : ℝ) * |∑ a ∈ Finset.range 4, P a 4| ≤
        2 * (((4 : ℕ) : ℝ) * ∑ a ∈ Finset.range 4, W a 4) := by
    calc
      ((4 : ℕ) : ℝ) * |∑ a ∈ Finset.range 4, P a 4|
          ≤ ((4 : ℕ) : ℝ) * (2 * ∑ a ∈ Finset.range 4, W a 4) :=
            mul_le_mul_of_nonneg_left hS hA
      _ = 2 * (((4 : ℕ) : ℝ) * ∑ a ∈ Finset.range 4, W a 4) := by ring
  have h3 :
      (((((4 : ℕ) + 1).choose 2 : ℕ)) : ℝ) * |P 4 (4 + 1)| ≤
        2 * ((((((4 : ℕ) + 1).choose 2 : ℕ)) : ℝ) * W 4 (4 + 1)) := by
    calc
      (((((4 : ℕ) + 1).choose 2 : ℕ)) : ℝ) * |P 4 (4 + 1)|
          ≤ (((((4 : ℕ) + 1).choose 2 : ℕ)) : ℝ) * (2 * W 4 (4 + 1)) :=
            mul_le_mul_of_nonneg_left hP hC
      _ = 2 * ((((((4 : ℕ) + 1).choose 2 : ℕ)) : ℝ) * W 4 (4 + 1)) := by ring
  have htri :
      |(∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, P a b) -
          ((4 : ℕ) : ℝ) * (∑ a ∈ Finset.range 4, P a 4) +
          (((((4 : ℕ) + 1).choose 2 : ℕ)) : ℝ) * P 4 (4 + 1)| ≤
        |∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, P a b| +
          ((4 : ℕ) : ℝ) * |∑ a ∈ Finset.range 4, P a 4| +
          (((((4 : ℕ) + 1).choose 2 : ℕ)) : ℝ) * |P 4 (4 + 1)| := by
    have e1 := abs_add_le
      ((∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, P a b) -
        ((4 : ℕ) : ℝ) * (∑ a ∈ Finset.range 4, P a 4))
      ((((((4 : ℕ) + 1).choose 2 : ℕ)) : ℝ) * P 4 (4 + 1))
    have e2 :
        |(∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, P a b) -
            ((4 : ℕ) : ℝ) * (∑ a ∈ Finset.range 4, P a 4)| ≤
          |∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, P a b| +
            |((4 : ℕ) : ℝ) * (∑ a ∈ Finset.range 4, P a 4)| := by
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
    have e3 :
        |((4 : ℕ) : ℝ) * (∑ a ∈ Finset.range 4, P a 4)| =
          ((4 : ℕ) : ℝ) * |∑ a ∈ Finset.range 4, P a 4| := by
      rw [abs_mul, abs_of_nonneg hA]
    have e4 :
        |(((((4 : ℕ) + 1).choose 2 : ℕ)) : ℝ) * P 4 (4 + 1)| =
          (((((4 : ℕ) + 1).choose 2 : ℕ)) : ℝ) * |P 4 (4 + 1)| := by
      rw [abs_mul, abs_of_nonneg hC]
    linarith
  have hmass : siteSwapMass W =
      (∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, W a b) +
        ((4 : ℕ) : ℝ) * (∑ a ∈ Finset.range 4, W a 4) +
        (((((4 : ℕ) + 1).choose 2 : ℕ)) : ℝ) * W 4 (4 + 1) := rfl
  rw [hmass]
  linarith [htri, hT, h2, h3]

end Parisi.SiteSwap.Proofs
