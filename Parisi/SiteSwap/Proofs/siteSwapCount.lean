module
public import Parisi.SiteSwap.Statements.Score

namespace Parisi.SiteSwap.Proofs

open Finset

private lemma inner_sum_const (w : ℕ → ℕ → ℝ) (r : ℝ) (hw : ∀ a b, a < b → w a b = r) (b : ℕ) :
    ∑ a ∈ range b, w a b = (b : ℝ) * r := by
  rw [sum_congr rfl (fun a ha => hw a b (mem_range.mp ha)), sum_const, card_range, nsmul_eq_mul]

private lemma group_one (w : ℕ → ℕ → ℝ) (r : ℝ) (hw : ∀ a b, a < b → w a b = r) :
    ∑ b ∈ range 4, ∑ a ∈ range b, w a b = 6 * r := by
  rw [sum_congr rfl (fun b _ => inner_sum_const w r hw b)]
  simp only [sum_range_succ, sum_range_zero]
  push_cast
  ring

private lemma group_two (w : ℕ → ℕ → ℝ) (r : ℝ) (hw : ∀ a b, a < b → w a b = r) :
    ∑ a ∈ range 4, w a 4 = 4 * r := by
  rw [sum_congr rfl (fun a ha => hw a 4 (mem_range.mp ha)), sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

private lemma choose_five_two : ((4 + 1 : ℕ).choose 2) = 10 := by
  norm_num [Nat.choose_two_right]

public theorem siteSwapCount : Parisi.siteSwapCountStatement := by
  intro w r hw
  unfold Parisi.siteSwapMass
  rw [group_one w r hw, group_two w r hw, hw 4 (4 + 1) (by norm_num), choose_five_two]
  push_cast
  ring

end Parisi.SiteSwap.Proofs
