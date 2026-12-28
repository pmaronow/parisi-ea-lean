module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Parisi

private theorem weight_eq {d : Dim} {L : Side} (s z : Torus d L) (hs : s ≠ 0)
    (hsym : ∀ x y, torusK d L x y = torusK d L y x) (hdiag : ∀ x, torusK d L x x = 0) :
    tayGWeight s z = torusK d L 0 z - torusK d L s z
      + (if z = 0 then torusK d L 0 s else 0) - (if z = s then torusK d L 0 s else 0) := by
  unfold tayGWeight
  by_cases h0 : z = 0
  · subst h0
    have hne : ¬ ((0 : Torus d L) = s) := fun h => hs h.symm
    simp [hne, hdiag, hsym s 0]
  · by_cases hz : z = s
    · subst hz
      simp [h0, hdiag]
    · simp [h0, hz]

private theorem shift_left {d : Dim} {L : Side} (x z : Torus d L)
    (hinv : ∀ x y z, torusK d L (x+z) (y+z) = torusK d L x y) :
    torusK d L x (x+z) = torusK d L 0 z := by
  have h := hinv 0 z x
  rw [zero_add, add_comm z x] at h
  exact h

private theorem shift_right {d : Dim} {L : Side} (x s z : Torus d L)
    (hinv : ∀ x y z, torusK d L (x+z) (y+z) = torusK d L x y) :
    torusK d L (x+s) (x+z) = torusK d L s z := by
  have h := hinv s z x
  rw [add_comm s x, add_comm z x] at h
  exact h

private theorem row_eq_sum {d : Dim} {L : Side} (s : Torus d L) (hs : s ≠ 0)
    (hsym : ∀ x y, torusK d L x y = torusK d L y x) (hdiag : ∀ x, torusK d L x x = 0)
    (hinv : ∀ x y z, torusK d L (x+z) (y+z) = torusK d L x y) (f : Torus d L → ℝ)
    (x : Torus d L) :
    (∑ y, torusK d L x y * f y) - (∑ y, torusK d L (x+s) y * f y)
      + torusK d L 0 s * (f x - f (x+s))
      = ∑ z, tayGWeight s z * f (x+z) := by
  have hA : ∑ y, torusK d L x y * f y = ∑ z, torusK d L 0 z * f (x+z) := by
    refine (Fintype.sum_equiv (Equiv.addLeft x) (fun z => torusK d L 0 z * f (x+z))
      (fun y => torusK d L x y * f y) (fun z => ?_)).symm
    show torusK d L 0 z * f (x+z) = torusK d L x (x+z) * f (x+z)
    rw [shift_left x z hinv]
  have hB : ∑ y, torusK d L (x+s) y * f y = ∑ z, torusK d L s z * f (x+z) := by
    refine (Fintype.sum_equiv (Equiv.addLeft x) (fun z => torusK d L s z * f (x+z))
      (fun y => torusK d L (x+s) y * f y) (fun z => ?_)).symm
    show torusK d L s z * f (x+z) = torusK d L (x+s) (x+z) * f (x+z)
    rw [shift_right x s z hinv]
  have hterm : ∀ z, tayGWeight s z * f (x+z) =
      torusK d L 0 z * f (x+z) - torusK d L s z * f (x+z)
        + (if z = 0 then torusK d L 0 s else 0) * f (x+z)
        - (if z = s then torusK d L 0 s else 0) * f (x+z) := by
    intro z
    rw [weight_eq s z hs hsym hdiag]
    split_ifs <;> ring
  have hC0 : ∑ z, (if z = 0 then torusK d L 0 s else 0) * f (x+z) = torusK d L 0 s * f x := by
    simp [ite_mul, Finset.sum_ite_eq']
  have hCs : ∑ z, (if z = s then torusK d L 0 s else 0) * f (x+z)
      = torusK d L 0 s * f (x+s) := by
    simp [ite_mul, Finset.sum_ite_eq']
  rw [Finset.sum_congr rfl fun z _ => hterm z]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hC0, hCs, hA, hB]
  ring

public theorem TayGRowEq : Parisi.TayGRowEqStatement := by
  unfold Parisi.TayGRowEqStatement Parisi.tayGRowEq
  intro d L hK s hs i j σ x
  unfold Parisi.tayGKernel at hK
  obtain ⟨hvp, -, hinv, -, -⟩ := hK
  obtain ⟨hsym, -, hdiag⟩ := hvp
  exact row_eq_sum s hs hsym hdiag hinv (fun y => Parisi.u σ i j y) x

end Parisi.TaylorExpansion.Proofs
