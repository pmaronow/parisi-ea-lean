module
public import Parisi.Regression.Statements.Residual

namespace Parisi.Regression.Proofs

private theorem coeff_sq_aux (d ω x y : ℝ) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    ((d : ℂ) * (((ω * x : ℝ) : ℂ) * Complex.I - ((2 * y : ℝ) : ℂ))) ^ 2
      = ((d ^ 2 * (4 - ω ^ 2) : ℝ) : ℂ)
        + ((-4 * ω * (d ^ 2 * (x * y)) : ℝ) : ℂ) * Complex.I := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hx' : (x : ℂ) ^ 2 = 1 := by exact_mod_cast hx
  have hy' : (y : ℂ) ^ 2 = 1 := by exact_mod_cast hy
  push_cast
  linear_combination ((d : ℂ) ^ 2 * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2) * hI
    - ((d : ℂ) ^ 2 * (ω : ℂ) ^ 2) * hx' + (4 * (d : ℂ) ^ 2) * hy'

private theorem sign_sq_aux (b : Bool) : Parisi.sign b ^ 2 = 1 := by
  cases b <;> norm_num [Parisi.sign]

public theorem RegBilinear : Parisi.RegBilinearStatement := by
  intro p _ s ω a τ
  have hterm : ∀ j : s.U, Parisi.regCoeff p s ω a τ j ^ 2
      = ((Parisi.regSD p s j ^ 2 * (4 - ω ^ 2) : ℝ) : ℂ)
        + ((-4 * ω * (Parisi.regSD p s j ^ 2
            * (Parisi.sign (τ 0 j) * Parisi.sign (τ a j))) : ℝ) : ℂ) * Complex.I := by
    intro j
    unfold Parisi.regCoeff
    exact coeff_sq_aux (Parisi.regSD p s j) ω (Parisi.sign (τ 0 j)) (Parisi.sign (τ a j))
      (sign_sq_aux _) (sign_sq_aux _)
  have hsum : ∑ j : s.U, Parisi.regCoeff p s ω a τ j ^ 2
      = ((∑ j : s.U, Parisi.regSD p s j ^ 2 * (4 - ω ^ 2) : ℝ) : ℂ)
        + ((∑ j : s.U, -4 * ω * (Parisi.regSD p s j ^ 2
            * (Parisi.sign (τ 0 j) * Parisi.sign (τ a j))) : ℝ) : ℂ) * Complex.I := by
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib]
    push_cast
    rw [Finset.sum_mul]
  have hH : Parisi.regH ω * Parisi.regDiag p s
      = (∑ j : s.U, Parisi.regSD p s j ^ 2 * (4 - ω ^ 2)) / 2 := by
    simp only [Parisi.regH, Parisi.regDiag, Parisi.Local.sqNorm]
    rw [← Finset.sum_mul]
    ring
  have hC : Parisi.regCov p s τ 0 a
      = ∑ j : s.U, Parisi.regSD p s j ^ 2 * (Parisi.sign (τ 0 j) * Parisi.sign (τ a j)) := by
    simp only [Parisi.regCov, Parisi.weighted, Parisi.u]
  have hB : ∑ j : s.U, -4 * ω * (Parisi.regSD p s j ^ 2
        * (Parisi.sign (τ 0 j) * Parisi.sign (τ a j)))
      = 2 * (-2 * ω * ∑ j : s.U, Parisi.regSD p s j ^ 2
          * (Parisi.sign (τ 0 j) * Parisi.sign (τ a j))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, hH, hC, hB]
  push_cast
  ring

end Parisi.Regression.Proofs
