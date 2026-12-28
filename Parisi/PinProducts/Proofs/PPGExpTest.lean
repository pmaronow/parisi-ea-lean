module
public import Parisi.PinProducts.Statements.Gaussian

namespace Parisi.PinProducts.Proofs

open MeasureTheory ProbabilityTheory

private theorem ppgExp_hasDerivAt (r x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (r * y)) (r * Real.exp (r * x)) x := by
  have h := ((hasDerivAt_id' x).const_mul r).exp
  convert h using 1
  ring

private theorem ppgExp_deriv (r x : ℝ) :
    deriv (fun y : ℝ => Real.exp (r * y)) x = r * Real.exp (r * x) :=
  (ppgExp_hasDerivAt r x).deriv

private theorem ppgExp_contDiff (r : ℝ) :
    ContDiff ℝ 1 (fun y : ℝ => Real.exp (r * y)) :=
  ContDiff.exp (contDiff_const.mul contDiff_id)

private theorem ppgExp_envelope (r x : ℝ) :
    |Real.exp (r * x)| + |r * Real.exp (r * x)| ≤
      Real.exp ((1 + |r|) * (1 + |x|)) := by
  have hpos : 0 < Real.exp (r * x) := Real.exp_pos _
  have h1 : 1 + |r| ≤ Real.exp |r| := by
    linarith [Real.add_one_le_exp |r|]
  have h2 : Real.exp (r * x) ≤ Real.exp (|r| * |x|) := by
    apply Real.exp_le_exp.mpr
    rw [← abs_mul]
    exact le_abs_self _
  have h3 : |r| + |r| * |x| ≤ (1 + |r|) * (1 + |x|) := by
    nlinarith [abs_nonneg x]
  calc |Real.exp (r * x)| + |r * Real.exp (r * x)|
      = (1 + |r|) * Real.exp (r * x) := by
        rw [abs_of_pos hpos, abs_mul, abs_of_pos hpos]
        ring
    _ ≤ Real.exp |r| * Real.exp (|r| * |x|) :=
        mul_le_mul h1 h2 hpos.le (Real.exp_pos _).le
    _ = Real.exp (|r| + |r| * |x|) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((1 + |r|) * (1 + |x|)) := Real.exp_le_exp.mpr h3

private theorem ppgExp_integral (r : ℝ) :
    ∫ x, Real.exp (r * x) ∂Parisi.standard = Real.exp (r ^ 2 / 2) := by
  have key : mgf (fun x : ℝ => x) Parisi.standard r = Real.exp (r ^ 2 / 2) := by
    have h0 : Parisi.standard = gaussianReal 0 1 := rfl
    rw [h0, congrFun mgf_fun_id_gaussianReal r]
    simp
  exact key

private theorem ppgExp_integrable (r : ℝ) :
    Integrable (fun x : ℝ => Real.exp (r * x)) Parisi.standard :=
  integrable_exp_mul_gaussianReal (μ := 0) (v := 1) r

public theorem PPGExpTest : Parisi.PPGExpTestStatement := by
  intro r
  dsimp only
  refine ⟨ppgExp_contDiff r, ⟨1 + |r|, by positivity, fun x => ?_⟩, ?_, ?_, ?_⟩
  · rw [ppgExp_deriv r x]
    exact ppgExp_envelope r x
  · funext x
    exact ppgExp_deriv r x
  · exact ppgExp_integrable r
  · exact ppgExp_integral r

end Parisi.PinProducts.Proofs
