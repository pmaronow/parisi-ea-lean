module
public import Parisi.Regression.Statements.Approximation

namespace Parisi.Regression.Proofs

open Parisi Parisi.Local

private lemma regZ_re_eq {C : Radius} (p : Parameters) (s : RegSite C) (ω : ℝ) (a : ℕ)
    (x : RegObs s.U) :
    (regZ p s ω a x).re = -(2 * regM p s a x) + regH ω * regDiag p s := by
  unfold regZ
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_I_re, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_sub, add_zero]

private lemma regH_diag_le {C : Radius} (p : Parameters) (s : RegSite C) (ω : ℝ)
    (hrow : regRowFacts p s) (hcov : regCovFacts p s) :
    regH ω * regDiag p s ≤ 2 * regT p C := by
  obtain ⟨-, -, -, -, -, -, hrowC⟩ := hrow
  obtain ⟨hD0, hDt, -, -⟩ := hcov
  have hH : regH ω ≤ 2 := by
    unfold regH
    nlinarith [sq_nonneg ω]
  have hT : p.t * regRow s ≤ regT p C :=
    mul_le_mul_of_nonneg_left hrowC p.ht.le
  have h1 : regH ω * regDiag p s ≤ 2 * regDiag p s :=
    mul_le_mul_of_nonneg_right hH hD0
  linarith

private lemma two_regZ_re_le {C : Radius} (p : Parameters) (s : RegSite C) (ω : ℝ) (a : ℕ)
    (x : RegObs s.U) (hrow : regRowFacts p s) (hcov : regCovFacts p s) :
    2 * (regZ p s ω a x).re ≤ -4 * regM p s a x + 4 * regT p C := by
  rw [regZ_re_eq]
  have h := regH_diag_le p s ω hrow hcov
  linarith

private lemma sq_exp_regZ_le {C : Radius} (p : Parameters) (s : RegSite C) (ω : ℝ) (a : ℕ)
    (x : RegObs s.U) (hrow : regRowFacts p s) (hcov : regCovFacts p s) :
    Real.exp (regZ p s ω a x).re ^ 2 ≤ Real.exp (4 * regT p C) * regTails (regM p s a x) := by
  have h1 : Real.exp (regZ p s ω a x).re ^ 2 = Real.exp (2 * (regZ p s ω a x).re) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (2 * (regZ p s ω a x).re)
      ≤ Real.exp (-4 * regM p s a x + 4 * regT p C) :=
    Real.exp_le_exp.mpr (two_regZ_re_le p s ω a x hrow hcov)
  have h3 : Real.exp (-4 * regM p s a x + 4 * regT p C)
      = Real.exp (4 * regT p C) * Real.exp (-4 * regM p s a x) := by
    rw [← Real.exp_add, add_comm]
  have h4 : Real.exp (-4 * regM p s a x) ≤ regTails (regM p s a x) := by
    unfold regTails
    linarith [Real.exp_pos (4 * regM p s a x)]
  have h5 : Real.exp (4 * regT p C) * Real.exp (-4 * regM p s a x)
      ≤ Real.exp (4 * regT p C) * regTails (regM p s a x) :=
    mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
  rw [h1]
  linarith

private lemma sq_exp_target_le {C : Radius} (p : Parameters) (s : RegSite C) (ω : ℝ) (a : ℕ)
    (x : RegObs s.U) (hA : (regTarget p s ω a x).re ≤ regA p C ω) :
    Real.exp (regTarget p s ω a x).re ^ 2 ≤ Real.exp (2 * regA p C ω) := by
  rw [sq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

public theorem RegSizeArithmetic : Parisi.RegSizeArithmeticStatement := by
  unfold Parisi.RegSizeArithmeticStatement
  intro p C s ω a hrow hcov hpre x
  unfold Parisi.regPrefactor at hpre
  obtain ⟨-, hpre2⟩ := hpre
  have hA : (regTarget p s ω a x).re ≤ regA p C ω := (hpre2 a x).1
  have hu := sq_exp_regZ_le p s ω a x hrow hcov
  have hv := sq_exp_target_le p s ω a x hA
  have hsize : regSize p s ω a x
      = Real.exp (regZ p s ω a x).re + Real.exp (regTarget p s ω a x).re := rfl
  rw [hsize]
  nlinarith [sq_nonneg (Real.exp (regZ p s ω a x).re - Real.exp (regTarget p s ω a x).re),
    hu, hv]

end Parisi.Regression.Proofs
