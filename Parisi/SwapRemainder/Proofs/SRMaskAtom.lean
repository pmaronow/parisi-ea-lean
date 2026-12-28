module
public import Parisi.SwapRemainder.Statements.Mask

namespace Parisi.SwapRemainder.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem flag_zero_or_one (Z : Finset (Torus d L)) (b s z : Torus d L) :
    sRMaskFlag Z b s z = 0 ∨ sRMaskFlag Z b s z = 1 := by
  unfold sRMaskFlag
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem flag_nonneg (Z : Finset (Torus d L)) (b s z : Torus d L) :
    0 ≤ sRMaskFlag Z b s z := by
  unfold sRMaskFlag
  split_ifs <;> norm_num

private theorem test_swap_eq (a : Atom d L) (n : ℕ) (hA : AtSites n a.offsets a.test)
    (b s x y : Torus d L) (σ : Config d L)
    (h : sRMaskFlag a.offsets b s (y - x) = 0) :
    a.test (move (sRMaskMove true b s y σ) x) = a.test (move σ x) := by
  have hA' : ∀ σ' τ : Config d L, (∀ i < n, ∀ z ∈ a.offsets, σ' i z = τ i z) →
      a.test σ' = a.test τ := hA
  have hn : ¬ (y - x + b ∈ a.offsets ∨ y - x + b + s ∈ a.offsets) := by
    intro hc
    unfold sRMaskFlag at h
    split_ifs at h
    exact one_ne_zero h
  apply hA'
  intro i _ z hz
  have hne1 : x + z ≠ y + b := by
    intro hc
    apply hn
    left
    have e : y - x + b = z := by
      calc y - x + b = (y + b) - x := by abel
        _ = (x + z) - x := by rw [hc]
        _ = z := by abel
    rw [e]
    exact hz
  have hne2 : x + z ≠ y + b + s := by
    intro hc
    apply hn
    right
    have e : y - x + b + s = z := by
      calc y - x + b + s = (y + b + s) - x := by abel
        _ = (x + z) - x := by rw [hc]
        _ = z := by abel
    rw [e]
    exact hz
  show σ i (Equiv.swap (y + b) (y + b + s) (x + z)) = σ i (x + z)
  rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

public theorem SRMaskAtom : Parisi.SRMaskAtomStatement := by
  unfold Parisi.SRMaskAtomStatement
  intro d L a n hU hA b s sw σ x y
  have hU' : ∀ τ : Config d L, |a.test τ| ≤ 1 := hU
  cases sw with
  | false =>
    have h0 : sRMaskMove false b s y σ = σ := rfl
    simp only [h0, sub_self, abs_zero]
    linarith [flag_nonneg a.offsets b s (y - x)]
  | true =>
    rcases flag_zero_or_one a.offsets b s (y - x) with h | h
    · have e := test_swap_eq a n hA b s x y σ h
      simp only [e, h, sub_self, abs_zero]
      norm_num
    · rw [h, abs_le]
      have h1 := abs_le.mp (hU' (move (sRMaskMove true b s y σ) x))
      have h2 := abs_le.mp (hU' (move σ x))
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Parisi.SwapRemainder.Proofs
