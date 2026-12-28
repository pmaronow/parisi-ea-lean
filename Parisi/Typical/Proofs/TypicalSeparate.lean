module
public import Parisi.Typical.Statements.Density

namespace Parisi.Typical.Proofs

private theorem character_ne_of_phase_shift (p : Parisi.Parameters) (x y : Parisi.Signed) (ω : ℝ)
    (h : -2 * ω * p.t * x.val = -2 * ω * p.t * y.val + Real.pi) :
    Parisi.Typical.character p ω x ≠ Parisi.Typical.character p ω y := by
  intro heq
  have hx : Parisi.Typical.character p ω x
      = Complex.exp (↑(-2 * ω * p.t * x.val) * Complex.I) := rfl
  have hy : Parisi.Typical.character p ω y
      = Complex.exp (↑(-2 * ω * p.t * y.val) * Complex.I) := rfl
  rw [hx, hy, h, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I] at heq
  apply Complex.exp_ne_zero (↑(-2 * ω * p.t * y.val) * Complex.I)
  linear_combination (-1 / 2 : ℂ) * heq

private theorem phase_shift_choice (p : Parisi.Parameters) (x y : Parisi.Signed)
    (hxy : x ≠ y) :
    -2 * (-Real.pi / (2 * p.t * (x.val - y.val))) * p.t * x.val
      = -2 * (-Real.pi / (2 * p.t * (x.val - y.val))) * p.t * y.val + Real.pi := by
  have hval : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  have hd : x.val - y.val ≠ 0 := sub_ne_zero.mpr hval
  have ht : p.t ≠ 0 := p.ht.ne'
  have hk : -2 * (-Real.pi / (2 * p.t * (x.val - y.val))) * p.t * (x.val - y.val) = Real.pi := by
    field_simp
  linear_combination hk

public theorem TypicalSeparate : Parisi.TypicalSeparateStatement := by
  intro p x y hxy
  exact ⟨-Real.pi / (2 * p.t * (x.val - y.val)),
    character_ne_of_phase_shift p x y _ (phase_shift_choice p x y hxy)⟩

end Parisi.Typical.Proofs
