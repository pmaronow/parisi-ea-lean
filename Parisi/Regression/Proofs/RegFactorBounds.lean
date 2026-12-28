module
public import Parisi.Regression.Statements.Approximation

namespace Parisi.Regression.Proofs

open Parisi Parisi.Local

private theorem regConstExp_re_eq (p : Parameters) (C : Radius) (s : RegSite C) (ω : ℝ) :
    (regConstExp p s ω).re = -(2 * regCenter p s) + regH ω * (p.t * regRow s) := by
  simp only [regConstExp, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, zero_sub]

private theorem regTarget_re_eq (p : Parameters) (C : Radius) (s : RegSite C) (ω : ℝ) (a : ℕ)
    (x : RegObs s.U) :
    (regTarget p s ω a x).re = -(2 * regCenter p s) + regH ω * (p.t * regRow s) := by
  simp only [regTarget, regConstExp, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, zero_sub, add_zero]

private theorem regPrefactor_of_bounds (p : Parameters) (C : Radius) (s : RegSite C) (ω : ℝ)
    (hrow : regRowFacts p s) (hcen : |regCenter p s| ≤ regTailBound p C) :
    regPrefactor p s ω := by
  unfold regRowFacts at hrow
  obtain ⟨-, -, -, -, -, h0, hC⟩ := hrow
  have ht : 0 ≤ p.t := p.ht.le
  have hT : 0 ≤ p.t * regRow s := mul_nonneg ht h0
  have hX : |regH ω * (p.t * regRow s)| ≤ |regH ω| * (p.t * C.val) := by
    rw [abs_mul, abs_of_nonneg hT]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC ht) (abs_nonneg _)
  have hXl : -(|regH ω| * (p.t * C.val)) ≤ regH ω * (p.t * regRow s) := (abs_le.mp hX).1
  have hXu : regH ω * (p.t * regRow s) ≤ |regH ω| * (p.t * C.val) := (abs_le.mp hX).2
  have hc : -regTailBound p C ≤ regCenter p s ∧ regCenter p s ≤ regTailBound p C :=
    abs_le.mp hcen
  have hA : regA p C ω = |regH ω| * (p.t * C.val) + 2 * regTailBound p C := rfl
  have hlo : -regA p C ω ≤ -(2 * regCenter p s) + regH ω * (p.t * regRow s) := by
    rw [hA]
    linarith [hc.2]
  have hup : -(2 * regCenter p s) + regH ω * (p.t * regRow s) ≤ regA p C ω := by
    rw [hA]
    linarith [hc.1]
  unfold regPrefactor
  refine ⟨?_, fun a x => ⟨?_, ?_⟩⟩
  · unfold regFactor
    rw [Complex.norm_exp, regConstExp_re_eq]
    exact Real.exp_le_exp.mpr hlo
  · rw [regTarget_re_eq]
    exact hup
  · rw [regTarget, regFactor, Parisi.Local.fourier, Complex.exp_add]

public theorem RegFactorBounds : Parisi.RegFactorBoundsStatement := by
  unfold Parisi.RegFactorBoundsStatement
  intro p C s ω hrow hcen
  exact regPrefactor_of_bounds p C s ω hrow hcen

end Parisi.Regression.Proofs
