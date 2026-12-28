module
public import Parisi.ComparisonRecursion.Statements.Scale

namespace Parisi.ComparisonRecursion.Proofs

private theorem cr_cube_bound (m : ℕ) (hm : 4 ≤ m) : 16 * m ≤ m ^ 3 := by
  have h1 : 4 * m ≤ m * m := Nat.mul_le_mul hm (le_refl m)
  have h2 : 4 * (4 * m) ≤ 4 * (m * m) := Nat.mul_le_mul (le_refl 4) h1
  have h3 : 4 * (m * m) ≤ m * (m * m) := Nat.mul_le_mul hm (le_refl (m * m))
  have e : m ^ 3 = m * (m * m) := by ring
  omega

private theorem cr_four_le (m : ℕ) (hm : 4 ≤ m) : 4 * m ≤ m ^ 3 := by
  have := cr_cube_bound m hm
  omega

private theorem cr_six_le (m : ℕ) (hm : 4 ≤ m) : 6 * m + 1 ≤ m ^ 3 := by
  have := cr_cube_bound m hm
  omega

private theorem cr_exp_ceil_le (c m : ℕ) (hm : 4 ≤ m) :
    2 * ⌈Real.exp ((c : ℝ) * (m : ℝ) ^ 2)⌉₊ ≤ ⌈Real.exp (((c + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2)⌉₊ := by
  have hc : (0 : ℝ) ≤ (c : ℝ) * (m : ℝ) ^ 2 := by positivity
  have hx1 : (1 : ℝ) ≤ Real.exp ((c : ℝ) * (m : ℝ) ^ 2) := Real.one_le_exp hc
  have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h16 : (16 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hE : (4 : ℝ) ≤ Real.exp ((m : ℝ) ^ 2) := by
    have := Real.add_one_le_exp ((m : ℝ) ^ 2)
    linarith
  have hsplit : Real.exp (((c + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2)
      = Real.exp ((c : ℝ) * (m : ℝ) ^ 2) * Real.exp ((m : ℝ) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hceil : (⌈Real.exp ((c : ℝ) * (m : ℝ) ^ 2)⌉₊ : ℝ) < Real.exp ((c : ℝ) * (m : ℝ) ^ 2) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hY : Real.exp ((c : ℝ) * (m : ℝ) ^ 2) * 4 ≤ Real.exp (((c + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hE (by linarith)
  have hYc : Real.exp (((c + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2)
      ≤ (⌈Real.exp (((c + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have key : (2 : ℝ) * (⌈Real.exp ((c : ℝ) * (m : ℝ) ^ 2)⌉₊ : ℝ)
      ≤ (⌈Real.exp (((c + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2)⌉₊ : ℝ) := by
    linarith
  exact_mod_cast key

private theorem cr_grow_step (X Y R : ℕ) (h : 2 * X ≤ Y) :
    X * (2 + (R + 1)) ≤ Y * (2 + R) := by
  have h3 : X * (2 + (R + 1)) ≤ X * (2 * (2 + R)) :=
    Nat.mul_le_mul (le_refl X) (by omega)
  have h4 : 2 * X * (2 + R) ≤ Y * (2 + R) := Nat.mul_le_mul h (le_refl _)
  have e : X * (2 * (2 + R)) = 2 * X * (2 + R) := by ring
  omega

public theorem CRRoom : Parisi.CRRoomStatement := by
  unfold Parisi.CRRoomStatement
  intro c m n v R hm
  refine ⟨?_, ?_, ?_⟩
  · unfold Parisi.Spatial.enlarge
    have h := cr_four_le m hm
    have e : (c + 1) * m ^ 3 = c * m ^ 3 + m ^ 3 := by ring
    rw [e]
    omega
  · unfold Parisi.Spatial.enlarge
    have h := cr_six_le m hm
    have e : (c + 1) * m ^ 3 = c * m ^ 3 + m ^ 3 := by ring
    rw [e]
    omega
  · unfold Parisi.Spatial.growRadius
    exact cr_grow_step _ _ R (cr_exp_ceil_le c m hm)

end Parisi.ComparisonRecursion.Proofs
