module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Parisi.ST.Ip

private lemma tilt_integral_eq {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (H T : Ω → ℝ)
    (u : ℝ) (g : Ω → ℝ) :
    ∫ x, g x ∂(ν.tilted fun x => H x + u * T x) =
      (∫ x, weight H T u x * g x ∂ν) / ∫ x, weight H T u x ∂ν := by
  rw [integral_tilted]
  simp only [weight, smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]

public theorem StIpQuotient : Parisi.StIpQuotientStatement := by
  unfold Parisi.StIpQuotientStatement
  intro Ω _ ν H T F s hν hw hF h1
  dsimp only
  have : NeZero ν := ⟨hν⟩
  unfold rawDeriv at hF h1
  obtain ⟨-, -, hI⟩ := hF
  obtain ⟨-, -, hZ0⟩ := h1
  have hZ : HasDerivAt (fun u => ∫ x, weight H T u x ∂ν) (∫ x, weight H T s x * T x ∂ν) s := by
    simpa only [mul_one, one_mul] using hZ0
  have hZs : 0 < ∫ x, weight H T s x ∂ν :=
    integral_exp_pos (f := fun x => H x + s * T x) hw
  have hfun : (fun u => ∫ x, F x ∂(ν.tilted fun x => H x + u * T x)) =
      fun u => (∫ x, weight H T u x * F x ∂ν) / ∫ x, weight H T u x ∂ν := by
    funext u
    exact tilt_integral_eq ν H T u F
  rw [hfun]
  have hdiv := HasDerivAt.div hI hZ hZs.ne'
  convert hdiv using 1
  rw [tilt_integral_eq ν H T s (fun x => F x * T x), tilt_integral_eq ν H T s T,
    tilt_integral_eq ν H T s F]
  have hZne : (∫ x, weight H T s x ∂ν) ≠ 0 := hZs.ne'
  field_simp

end Parisi.SingleTransfer.Proofs
