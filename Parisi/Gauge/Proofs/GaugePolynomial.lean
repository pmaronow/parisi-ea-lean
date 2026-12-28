module
public import Parisi.Gauge.Statements.Curvature
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Parisi.Gauge.Proofs

private lemma gaugePoly_deriv_eq (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (b c q k : ℝ) :
    deriv (fun r => c + b * r + q * r ^ 2 / 2 + k * f r) =
      fun r => b + q * r + k * deriv f r := by
  funext r
  have h1 : HasDerivAt (fun r : ℝ => c + b * r) (0 + b * 1) r :=
    (hasDerivAt_const r c).add ((hasDerivAt_id' r).const_mul b)
  have h2 : HasDerivAt (fun r : ℝ => q * r ^ 2 / 2)
      (q * ((2 : ℕ) * r ^ (2 - 1)) / 2) r :=
    ((hasDerivAt_pow 2 r).const_mul q).div_const 2
  have h3 : HasDerivAt (fun r : ℝ => k * f r) (k * deriv f r) r :=
    ((hfd r).hasDerivAt).const_mul k
  have hg : HasDerivAt (fun r => c + b * r + q * r ^ 2 / 2 + k * f r)
      (b + q * r + k * deriv f r) r := by
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    push_cast
    ring
  exact hg.deriv

private lemma gaugePoly_second_eq (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (b q k : ℝ) :
    deriv (fun r => b + q * r + k * deriv f r) 0 = q + k * deriv (deriv f) 0 := by
  have hdf : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    (hf.differentiable_deriv_two 0).hasDerivAt
  have h1 : HasDerivAt (fun r : ℝ => b + q * r) (0 + q * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) b).add ((hasDerivAt_id' (0 : ℝ)).const_mul q)
  have h2 : HasDerivAt (fun r : ℝ => k * deriv f r) (k * deriv (deriv f) 0) 0 :=
    hdf.const_mul k
  have hs : HasDerivAt (fun r : ℝ => b + q * r + k * deriv f r)
      (q + k * deriv (deriv f) 0) 0 := by
    refine (h1.add h2).congr_deriv ?_
    ring
  exact hs.deriv

public theorem GaugePolynomial : Parisi.GaugePolynomialStatement := by
  unfold Parisi.GaugePolynomialStatement
  intro f hf b c q k
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  rw [gaugePoly_deriv_eq f hfd b c q k]
  exact gaugePoly_second_eq f hf b q k

end Parisi.Gauge.Proofs
