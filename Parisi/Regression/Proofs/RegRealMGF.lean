module
public import Parisi.Regression.Statements.Moments

open MeasureTheory

namespace Parisi.Regression.Proofs

private theorem cexp_lin_eq_ofReal {I : Type} [Fintype I] (b z : I → ℝ) :
    Complex.exp (∑ i, (b i : ℂ) * ((z i : ℝ) : ℂ)) =
      ((Real.exp (Parisi.Local.lin b z) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  simp [Parisi.Local.lin]

private theorem re_cexp_lin {I : Type} [Fintype I] (b z : I → ℝ) :
    RCLike.re (Complex.exp (∑ i, (b i : ℂ) * ((z i : ℝ) : ℂ))) =
      Real.exp (Parisi.Local.lin b z) := by
  rw [cexp_lin_eq_ofReal]
  exact Complex.ofReal_re _

private theorem half_sum_sq_eq {I : Type} [Fintype I] (b : I → ℝ) :
    (∑ i, (b i : ℂ) ^ 2) / 2 = ((Parisi.Local.sqNorm b / 2 : ℝ) : ℂ) := by
  simp [Parisi.Local.sqNorm]

public theorem RegRealMGF : Parisi.RegRealMGFStatement := by
  unfold Parisi.RegRealMGFStatement
  intro hG V _
  unfold Parisi.regMGF
  intro b
  have hint : Integrable (fun z : V → ℝ => Complex.exp (∑ i, (b i : ℂ) * ((z i : ℝ) : ℂ)))
      (Parisi.iid V).toMeasure := (hG.2.2.1 V (fun j => (b j : ℂ))).1
  have heq : (∫ z : V → ℝ, Complex.exp (∑ i, (b i : ℂ) * ((z i : ℝ) : ℂ))
      ∂(Parisi.iid V).toMeasure) = Complex.exp ((∑ i, (b i : ℂ) ^ 2) / 2) :=
    (hG.2.2.1 V (fun j => (b j : ℂ))).2
  have hfun : (fun z : V → ℝ => RCLike.re (Complex.exp (∑ i, (b i : ℂ) * ((z i : ℝ) : ℂ))))
      = fun z => Real.exp (Parisi.Local.lin b z) :=
    funext (fun z => re_cexp_lin b z)
  have hre := integral_re hint
  rw [hfun, heq, half_sum_sq_eq] at hre
  constructor
  · have h := hint.re
    rw [hfun] at h
    exact h
  · rw [hre]
    exact Complex.exp_ofReal_re _

end Parisi.Regression.Proofs
