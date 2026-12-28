module
public import Parisi.PinProducts.Statements.Finish

namespace Parisi.PinProducts.Proofs

private theorem restore_mul_sq_le (k b : ℕ) (hkb : k ≤ b) :
    ((k+1 : ℕ) : ℝ)^2 * (b : ℝ) ≤ 4 * (b : ℝ)^3 := by
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · subst hb0
    simp
  · have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbpos
    have hk : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
    have hk1 : ((k+1 : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by
      push_cast
      linarith
    have hk0 : (0 : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by positivity
    have hsq : ((k+1 : ℕ) : ℝ)^2 ≤ (2 * (b : ℝ))^2 :=
      pow_le_pow_left₀ hk0 hk1 2
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hsq hb0
    calc ((k+1 : ℕ) : ℝ)^2 * (b : ℝ) ≤ (2 * (b : ℝ))^2 * (b : ℝ) := h2
      _ = 4 * (b : ℝ)^3 := by ring

private theorem exp_tail_le (D : ℝ) (hD : 1 ≤ D) :
    Real.exp (-D^5) ≤ Real.exp (-D^2) := by
  apply Real.exp_le_exp.mpr
  have h : D^2 ≤ D^5 := pow_le_pow_right₀ hD (by norm_num)
  linarith

private theorem cube_le_size (b m : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    (b : ℝ)^3 ≤ Parisi.PP.size b m D := by
  have h1 : 0 ≤ ((b : ℝ)^2 + (m : ℝ)) * D :=
    mul_nonneg (by positivity) (by linarith)
  unfold Parisi.PP.size
  linarith

public theorem PPRestoreCost : Parisi.PPRestoreCostStatement := by
  unfold Parisi.PPRestoreCostStatement
  intro H D b k m hH hD hkb
  have hH0 : 0 ≤ H := hH.le
  have hE' : 0 ≤ Real.exp (-D^5) := (Real.exp_pos _).le
  have key := restore_mul_sq_le k b hkb
  have hsz := cube_le_size b m D hD
  have hsz0 : 0 ≤ Parisi.PP.size b m D := le_trans (by positivity) hsz
  have step1 : H * (((k+1 : ℕ) : ℝ)^2 * (b : ℝ)) * Real.exp (-D^5)
      ≤ H * (4 * (b : ℝ)^3) * Real.exp (-D^5) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key hH0) hE'
  have step2 : H * (4 * (b : ℝ)^3) * Real.exp (-D^5)
      ≤ H * (4 * Parisi.PP.size b m D) * Real.exp (-D^5) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hH0) hE'
  have step3 : H * (4 * Parisi.PP.size b m D) * Real.exp (-D^5)
      ≤ H * (4 * Parisi.PP.size b m D) * Real.exp (-D^2) :=
    mul_le_mul_of_nonneg_left (exp_tail_le D hD)
      (mul_nonneg hH0 (by linarith))
  have eq : 4 * H * Parisi.PP.size b m D * Real.exp (-D^2)
      = H * (4 * Parisi.PP.size b m D) * Real.exp (-D^2) := by ring
  have eq2 : H * ((k+1 : ℕ) : ℝ)^2 * (b : ℝ) * Real.exp (-D^5)
      = H * (((k+1 : ℕ) : ℝ)^2 * (b : ℝ)) * Real.exp (-D^5) := by ring
  rw [eq, eq2]
  exact le_trans step1 (le_trans step2 step3)

end Parisi.PinProducts.Proofs
