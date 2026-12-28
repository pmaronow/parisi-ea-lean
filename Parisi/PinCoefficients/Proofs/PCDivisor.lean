module
public import Parisi.PinCoefficients.Statements.Selector

namespace Parisi.PinCoefficients.Proofs

private lemma one_le_mgf {ι : Type} [Fintype ι] (p : Parisi.Parameters) (α : ι → ℕ) :
    1 ≤ Parisi.PC.mgf p α := by
  apply Real.one_le_exp
  apply mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.hγ.le)
  exact Finset.sum_nonneg fun x _ => sq_nonneg _

private lemma one_le_factorial_prod {ι : Type} [Fintype ι] (α : ι → ℕ) :
    1 ≤ ∏ x, ((α x).factorial : ℝ) :=
  Finset.one_le_prod₀ fun _ _ => Nat.one_le_cast.mpr (Nat.factorial_pos _)

public theorem PCDivisor : Parisi.PCDivisorStatement := by
  intro ι _ p d α r
  have h1 : 0 ≤ Parisi.PC.tau d ^ (∑ x, α x) := pow_nonneg (Real.exp_pos _).le _
  have h2 : 0 ≤ Parisi.PC.mgf p α := (Real.exp_pos _).le
  have hP : 1 ≤ ∏ x, ((α x).factorial : ℝ) := one_le_factorial_prod α
  have hP0 : 0 ≤ ∏ x, ((α x).factorial : ℝ) := zero_le_one.trans hP
  have hMP : 1 ≤ Parisi.PC.mgf p α * ∏ x, ((α x).factorial : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mgf p α) hP
  have key : |Parisi.PC.tau d ^ (∑ x, α x) * Parisi.PC.mgf p α * r *
      ∏ x, ((α x).factorial : ℝ)| =
      Parisi.PC.tau d ^ (∑ x, α x) * Parisi.PC.mgf p α * |r| *
      ∏ x, ((α x).factorial : ℝ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg hP0]
  rw [key]
  calc Parisi.PC.tau d ^ (∑ x, α x) * |r|
      = Parisi.PC.tau d ^ (∑ x, α x) * |r| * 1 := (mul_one _).symm
    _ ≤ Parisi.PC.tau d ^ (∑ x, α x) * |r| * (Parisi.PC.mgf p α * ∏ x, ((α x).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hMP (mul_nonneg h1 (abs_nonneg r))
    _ = Parisi.PC.tau d ^ (∑ x, α x) * Parisi.PC.mgf p α * |r| *
          ∏ x, ((α x).factorial : ℝ) := by ring

end Parisi.PinCoefficients.Proofs
