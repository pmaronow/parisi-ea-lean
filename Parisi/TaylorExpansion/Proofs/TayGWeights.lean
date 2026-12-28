module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Spatial Contracts

variable {d : Dim} {L : Side}

private theorem kernel_parts (h : tayGKernel d L) :
    ((∀ x y : Torus d L, torusK d L x y = torusK d L y x) ∧
      (∀ x y : Torus d L, 0 ≤ torusK d L x y) ∧ (∀ x : Torus d L, torusK d L x x = 0)) ∧
    (∀ x : Torus d L, ∑ z, torusK d L x z = 1) ∧
    (∀ x y z : Torus d L, torusK d L (x + z) (y + z) = torusK d L x y) ∧
    (∀ x y : Torus d L, torusK d L x y ≠ 0 → radius y ≤ radius x + 1) ∧
    radius (0 : Torus d L) = 0 :=
  h

private theorem weight_abs_le (hnn : ∀ x y : Torus d L, 0 ≤ torusK d L x y)
    (s z : Torus d L) : |tayGWeight s z| ≤ torusK d L 0 z + torusK d L s z := by
  unfold tayGWeight
  split_ifs with hc
  · rw [abs_zero]
    exact add_nonneg (hnn 0 z) (hnn s z)
  · have h0 := hnn 0 z
    have hs := hnn s z
    rw [abs_le]
    constructor <;> linarith

private theorem weight_mass (hnn : ∀ x y : Torus d L, 0 ≤ torusK d L x y)
    (hrow : ∀ x : Torus d L, ∑ z, torusK d L x z = 1) (s : Torus d L) :
    ∑ z, |tayGWeight s z| ≤ 2 := by
  have h1 : ∑ z, |tayGWeight s z| ≤ ∑ z, (torusK d L 0 z + torusK d L s z) :=
    Finset.sum_le_sum fun z _ => weight_abs_le hnn s z
  rw [Finset.sum_add_distrib, hrow 0, hrow s] at h1
  linarith

private theorem weight_radius
    (hrad : ∀ x y : Torus d L, torusK d L x y ≠ 0 → radius y ≤ radius x + 1)
    (hr0 : radius (0 : Torus d L) = 0) (s z : Torus d L)
    (hw : tayGWeight s z ≠ 0) : radius z ≤ radius s + 1 := by
  have hc : ¬ (z = 0 ∨ z = s) := fun hc => hw (by unfold tayGWeight; simp only [hc, ↓reduceIte])
  unfold tayGWeight at hw
  simp only [hc, ↓reduceIte] at hw
  by_cases h1 : torusK d L s z ≠ 0
  · exact hrad s z h1
  · have h1' : torusK d L s z = 0 := not_not.mp h1
    have h2 : torusK d L 0 z ≠ 0 := by
      intro h2
      apply hw
      simp [h1', h2]
    have h3 := hrad 0 z h2
    rw [hr0] at h3
    omega

private theorem weight_reflect (hsym : ∀ x y : Torus d L, torusK d L x y = torusK d L y x)
    (htrans : ∀ x y z : Torus d L, torusK d L (x + z) (y + z) = torusK d L x y)
    (s z : Torus d L) : tayGWeight s (s - z) = -tayGWeight s z := by
  by_cases hz0 : z = 0
  · rw [hz0]
    simp [tayGWeight]
  by_cases hzs : z = s
  · rw [hzs, sub_self]
    simp [tayGWeight]
  have e1 : torusK d L 0 (s - z) = torusK d L z s := by
    have h := htrans 0 (s - z) z
    rw [zero_add, sub_add_cancel] at h
    exact h.symm
  have e2 : torusK d L s (s - z) = torusK d L z 0 := by
    have h := htrans s (s - z) (z - s)
    rw [show s + (z - s) = z by abel, show s - z + (z - s) = 0 by abel] at h
    exact h.symm
  have hA : ¬ (s - z = 0 ∨ s - z = s) := by
    rintro (h | h)
    · exact hzs (sub_eq_zero.mp h).symm
    · exact hz0 (sub_eq_self.mp h)
  have hB : ¬ (z = 0 ∨ z = s) := not_or.mpr ⟨hz0, hzs⟩
  unfold tayGWeight
  simp only [hA, hB, ↓reduceIte]
  linarith [e1, e2, hsym z s, hsym z 0]

private theorem tayGWeights_of (h : tayGKernel d L) (s : Torus d L) : tayGWeights s := by
  obtain ⟨⟨hsym, hnn, -⟩, hrow, htrans, hrad, hr0⟩ := kernel_parts h
  unfold tayGWeights
  exact ⟨weight_mass hnn hrow s, fun z hw => weight_radius hrad hr0 s z hw,
    weight_reflect hsym htrans s⟩

public theorem TayGWeights : Parisi.TayGWeightsStatement :=
  fun _ _ h s _ => tayGWeights_of h s

end Parisi.TaylorExpansion.Proofs
