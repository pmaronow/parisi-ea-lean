module
public import Parisi.SwapRemainder.Statements.Score

namespace Parisi.SwapRemainder.Proofs

private theorem srCount_inner (H h : ℕ) (B : ℝ) (v : ℕ → ℕ → ℝ) (hH : h + 2 ≤ H)
    (hB : 0 ≤ B) (hv : ∀ a a' : ℕ, a < a' → a' < H → v a a' ≤ B) (a' : ℕ) (ha' : a' < h) :
    ∑ a ∈ Finset.range a', v a a' ≤ (h:ℝ) * B := by
  have h1 : ∑ a ∈ Finset.range a', v a a' ≤ (Finset.range a').card • B :=
    Finset.sum_le_card_nsmul _ _ _ (fun a ha => hv a a' (Finset.mem_range.1 ha) (by omega))
  rw [Finset.card_range, nsmul_eq_mul] at h1
  have h2 : (a':ℝ) ≤ h := by exact_mod_cast ha'.le
  have h3 : (a':ℝ) * B ≤ (h:ℝ) * B := mul_le_mul_of_nonneg_right h2 hB
  linarith

private theorem srCount_first (H h : ℕ) (B : ℝ) (v : ℕ → ℕ → ℝ) (hH : h + 2 ≤ H)
    (hB : 0 ≤ B) (hv : ∀ a a' : ℕ, a < a' → a' < H → v a a' ≤ B) :
    ∑ a' ∈ Finset.range h, ∑ a ∈ Finset.range a', v a a' ≤ (h:ℝ) * ((h:ℝ) * B) := by
  have h1 := Finset.sum_le_card_nsmul (Finset.range h) (fun a' => ∑ a ∈ Finset.range a', v a a')
    ((h:ℝ) * B) (fun a' ha' => srCount_inner H h B v hH hB hv a' (Finset.mem_range.1 ha'))
  rw [Finset.card_range, nsmul_eq_mul] at h1
  exact h1

private theorem srCount_second (H h : ℕ) (B : ℝ) (v : ℕ → ℕ → ℝ) (hH : h + 2 ≤ H)
    (hv : ∀ a a' : ℕ, a < a' → a' < H → v a a' ≤ B) :
    ∑ a ∈ Finset.range h, v a h ≤ (h:ℝ) * B := by
  have h1 : ∑ a ∈ Finset.range h, v a h ≤ (Finset.range h).card • B :=
    Finset.sum_le_card_nsmul _ _ _ (fun a ha => hv a h (Finset.mem_range.1 ha) (by omega))
  rw [Finset.card_range, nsmul_eq_mul] at h1
  exact h1

private theorem srCount_choose (H h : ℕ) (hH : h + 2 ≤ H) :
    (((h+1).choose 2 : ℕ) : ℝ) ≤ (H:ℝ) * H := by
  have e : h + 1 - 1 = h := by omega
  have hN : (h+1).choose 2 ≤ H * H := by
    rw [Nat.choose_two_right, e]
    exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul (by omega) (by omega))
  exact_mod_cast hN

public theorem SRScoreCount : Parisi.SRScoreCountStatement := by
  unfold Parisi.SRScoreCountStatement
  intro H h v B hH hB hv
  unfold Parisi.sRScoreSum
  have hF := srCount_first H h B v hH hB hv
  have hS := srCount_second H h B v hH hv
  have hT : v h (h+1) ≤ B := hv h (h+1) (by omega) (by omega)
  have hC := srCount_choose H h hH
  have hh0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have hhH : (h:ℝ) ≤ H := by exact_mod_cast (by omega : h ≤ H)
  have hR2 : (h:ℝ) * ∑ a ∈ Finset.range h, v a h ≤ (h:ℝ) * ((h:ℝ) * B) :=
    mul_le_mul_of_nonneg_left hS hh0
  have hR3 : ((h+1).choose 2 : ℝ) * v h (h+1) ≤ ((h+1).choose 2 : ℝ) * B :=
    mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
  have hR4 : ((h+1).choose 2 : ℝ) * B ≤ ((H:ℝ) * H) * B :=
    mul_le_mul_of_nonneg_right hC hB
  have hHH : (h:ℝ) * h ≤ (H:ℝ) * H := mul_le_mul hhH hhH hh0 (le_trans hh0 hhH)
  have hR5 : (h:ℝ) * ((h:ℝ) * B) ≤ ((H:ℝ) * H) * B := by
    linarith [mul_le_mul_of_nonneg_right hHH hB]
  linarith

end Parisi.SwapRemainder.Proofs
