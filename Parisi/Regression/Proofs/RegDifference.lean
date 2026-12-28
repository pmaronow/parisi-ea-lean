module
public import Parisi.Regression.Statements.Approximation

namespace Parisi.Regression.Proofs

private lemma regDiffFourTerms (α β γ δ : ℝ) :
    ‖((α : ℝ) : ℂ) * Complex.I - ((β : ℝ) : ℂ) + ((γ : ℝ) : ℂ) + ((δ : ℝ) : ℂ) * Complex.I‖ ≤
      |α| + |β| + |γ| + |δ| := by
  calc ‖((α : ℝ) : ℂ) * Complex.I - ((β : ℝ) : ℂ) + ((γ : ℝ) : ℂ) + ((δ : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((α : ℝ) : ℂ) * Complex.I - ((β : ℝ) : ℂ) + ((γ : ℝ) : ℂ)‖ +
          ‖((δ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ ≤ (‖((α : ℝ) : ℂ) * Complex.I - ((β : ℝ) : ℂ)‖ + ‖((γ : ℝ) : ℂ)‖) +
          ‖((δ : ℝ) : ℂ) * Complex.I‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ ((‖((α : ℝ) : ℂ) * Complex.I‖ + ‖((β : ℝ) : ℂ)‖) + ‖((γ : ℝ) : ℂ)‖) +
          ‖((δ : ℝ) : ℂ) * Complex.I‖ := by
        gcongr
        exact norm_sub_le _ _
    _ = |α| + |β| + |γ| + |δ| := by
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma regDiffPointBound {C : Parisi.Local.Radius} (p : Parisi.Parameters) (s : Parisi.RegSite C)
    (ω : ℝ) (a : ℕ) (hc : Parisi.regCovFacts p s) (x : Parisi.RegObs s.U) :
    Parisi.regDiff p s ω a x ≤ |ω| * |Parisi.regM p s 0 x - Parisi.regCenter p s| +
      2 * |Parisi.regM p s a x - Parisi.regCenter p s| +
      (|Parisi.regH ω| + 2 * |ω|) * Parisi.regD p * Parisi.regB s := by
  have hdiag : |Parisi.regDiag p s - p.t * Parisi.regRow s| ≤ Parisi.regD p * Parisi.regB s :=
    hc.2.2.1
  have hcov : |Parisi.regCov p s x.2 0 a - p.t * Parisi.regR s x.2 0 a| ≤
      Parisi.regD p * Parisi.regB s :=
    hc.2.2.2 x.2 0 a
  have key : Parisi.regZ p s ω a x - Parisi.regTarget p s ω a x =
      ((ω * (Parisi.regM p s 0 x - Parisi.regCenter p s) : ℝ) : ℂ) * Complex.I
      - ((2 * (Parisi.regM p s a x - Parisi.regCenter p s) : ℝ) : ℂ)
      + ((Parisi.regH ω * (Parisi.regDiag p s - p.t * Parisi.regRow s) : ℝ) : ℂ)
      + ((-2 * ω * (Parisi.regCov p s x.2 0 a - p.t * Parisi.regR s x.2 0 a) : ℝ) : ℂ)
        * Complex.I := by
    unfold Parisi.regZ Parisi.regTarget Parisi.regConstExp
    push_cast
    ring
  have hn := regDiffFourTerms
    (ω * (Parisi.regM p s 0 x - Parisi.regCenter p s))
    (2 * (Parisi.regM p s a x - Parisi.regCenter p s))
    (Parisi.regH ω * (Parisi.regDiag p s - p.t * Parisi.regRow s))
    (-2 * ω * (Parisi.regCov p s x.2 0 a - p.t * Parisi.regR s x.2 0 a))
  have h1 : |ω * (Parisi.regM p s 0 x - Parisi.regCenter p s)| =
      |ω| * |Parisi.regM p s 0 x - Parisi.regCenter p s| := abs_mul _ _
  have h2 : |2 * (Parisi.regM p s a x - Parisi.regCenter p s)| =
      2 * |Parisi.regM p s a x - Parisi.regCenter p s| := by
    rw [abs_mul, abs_two]
  have h3 : |Parisi.regH ω * (Parisi.regDiag p s - p.t * Parisi.regRow s)| ≤
      |Parisi.regH ω| * (Parisi.regD p * Parisi.regB s) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hdiag (abs_nonneg _)
  have h4 : |-2 * ω * (Parisi.regCov p s x.2 0 a - p.t * Parisi.regR s x.2 0 a)| ≤
      2 * |ω| * (Parisi.regD p * Parisi.regB s) := by
    rw [abs_mul, abs_mul, abs_neg, abs_two]
    exact mul_le_mul_of_nonneg_left hcov (by positivity)
  unfold Parisi.regDiff
  rw [key]
  refine le_trans hn ?_
  rw [h1, h2]
  have hexp : (|Parisi.regH ω| + 2 * |ω|) * Parisi.regD p * Parisi.regB s =
      |Parisi.regH ω| * (Parisi.regD p * Parisi.regB s) +
        2 * |ω| * (Parisi.regD p * Parisi.regB s) := by ring
  rw [hexp]
  linarith

private lemma regDifferenceStatement_proof : Parisi.RegDifferenceStatement := by
  unfold Parisi.RegDifferenceStatement
  intro p C s ω a hc x
  exact regDiffPointBound p s ω a hc x

public theorem RegDifference : Parisi.RegDifferenceStatement :=
  regDifferenceStatement_proof

end Parisi.Regression.Proofs
