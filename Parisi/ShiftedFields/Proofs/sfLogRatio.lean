module
public import Parisi.ShiftedFields.Statements.Scalar

namespace Parisi.ShiftedFields.Proofs

open ProbabilityTheory

private theorem log_gaussianPDFReal_pos (s : ℝ) (hs : 0 < s) (x : ℝ) :
    Real.log (gaussianPDFReal 0 s.toNNReal x) =
      -(Real.log (2 * Real.pi) + Real.log s) / 2 - x ^ 2 / 2 * s⁻¹ := by
  have hv : ((s.toNNReal : NNReal) : ℝ) = s := Real.coe_toNNReal s hs.le
  have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * s) := Real.sqrt_pos.2 (mul_pos h2pi hs)
  rw [gaussianPDFReal, hv, Real.log_mul (inv_pos.2 hsqrt).ne' (Real.exp_ne_zero _),
    Real.log_exp, Real.log_inv, Real.log_sqrt (mul_pos h2pi hs).le,
    Real.log_mul h2pi.ne' hs.ne']
  ring

public theorem sfLogRatio : Parisi.sfLogRatioStatement := by
  unfold Parisi.sfLogRatioStatement
  intro γ u hγ hu x
  have hγu : 0 < γ + u := by linarith
  have hnum : gaussianPDFReal 0 (γ + u).toNNReal x ≠ 0 :=
    (gaussianPDFReal_pos 0 (γ + u).toNNReal x (Real.toNNReal_pos.2 hγu).ne').ne'
  have hden : gaussianPDFReal 0 γ.toNNReal x ≠ 0 :=
    (gaussianPDFReal_pos 0 γ.toNNReal x (Real.toNNReal_pos.2 hγ).ne').ne'
  have hratio : 1 + u / γ = (γ + u) / γ := by
    rw [add_div, div_self hγ.ne']
  have hlog : Real.log (1 + u / γ) = Real.log (γ + u) - Real.log γ := by
    rw [hratio, Real.log_div hγu.ne' hγ.ne']
  rw [Real.log_div hnum hden, log_gaussianPDFReal_pos (γ + u) hγu x,
    log_gaussianPDFReal_pos γ hγ x]
  unfold Parisi.sfQuadratic
  rw [hlog]
  ring

end Parisi.ShiftedFields.Proofs
