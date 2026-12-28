module
public import Parisi.CavityApproximation.Statements.FiniteDerivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Parisi.CavityApproximation.Proofs

private theorem hasDerivAt_sumExp (a b h : ℝ) :
    HasDerivAt (fun x : ℝ => a * Real.exp x + b * Real.exp (-x))
      (a * Real.exp h + b * (Real.exp (-h) * -1)) h := by
  have h1 : HasDerivAt (fun x : ℝ => a * Real.exp x) (a * Real.exp h) h :=
    (Real.hasDerivAt_exp h).const_mul a
  have h2 : HasDerivAt (fun x : ℝ => b * Real.exp (-x)) (b * (Real.exp (-h) * -1)) h :=
    (((hasDerivAt_id' h).neg).exp).const_mul b
  exact h1.add h2

private theorem hasDerivAt_diffExp (a b h : ℝ) :
    HasDerivAt (fun x : ℝ => a * Real.exp x - b * Real.exp (-x))
      (a * Real.exp h - b * (Real.exp (-h) * -1)) h := by
  have h1 : HasDerivAt (fun x : ℝ => a * Real.exp x) (a * Real.exp h) h :=
    (Real.hasDerivAt_exp h).const_mul a
  have h2 : HasDerivAt (fun x : ℝ => b * Real.exp (-x)) (b * (Real.exp (-h) * -1)) h :=
    (((hasDerivAt_id' h).neg).exp).const_mul b
  exact h1.sub h2

private theorem denom_ne_zero (a b h : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * Real.exp h + b * Real.exp (-h) ≠ 0 := by
  have h1 := Real.exp_pos h
  have h2 := Real.exp_pos (-h)
  positivity

private theorem tilt_hasDerivAt (a b h : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (caTilt a b) (caSlope a b h) h := by
  have hne := denom_ne_zero a b h ha hb
  have hlog := (hasDerivAt_sumExp a b h).log hne
  have e : caTilt a b = fun x : ℝ => Real.log (a * Real.exp x + b * Real.exp (-x)) := rfl
  rw [e]
  convert hlog using 1
  unfold caSlope
  ring

private theorem slope_hasDerivAt (a b h : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (caSlope a b) (1 - caSlope a b h ^ 2) h := by
  have hne := denom_ne_zero a b h ha hb
  have hq := (hasDerivAt_diffExp a b h).div (hasDerivAt_sumExp a b h) hne
  have e : caSlope a b = fun x : ℝ =>
      (a * Real.exp x - b * Real.exp (-x)) / (a * Real.exp x + b * Real.exp (-x)) := rfl
  rw [e]
  convert hq using 1
  dsimp only
  field_simp
  ring

public theorem caScalarDeriv : Parisi.caScalarDerivStatement := by
  unfold Parisi.caScalarDerivStatement
  intro a b ha hb h
  exact ⟨tilt_hasDerivAt a b h ha hb, slope_hasDerivAt a b h ha hb⟩

end Parisi.CavityApproximation.Proofs
