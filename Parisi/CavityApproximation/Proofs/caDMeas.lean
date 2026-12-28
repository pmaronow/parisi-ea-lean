module
public import Parisi.CavityApproximation.Statements.FiniteDerivative

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private lemma measurable_caPlus_aux (n : ℕ) :
    Measurable (fun y : CaVec n => caPlus y) := by
  unfold caPlus caAvg
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact Real.measurable_exp.comp (measurable_pi_apply i)

private lemma measurable_caMinus_aux (n : ℕ) :
    Measurable (fun y : CaVec n => caMinus y) := by
  unfold caMinus caAvg
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact Real.measurable_exp.comp (measurable_pi_apply i).neg

private lemma measurable_caD_aux (n : ℕ) (h : ℝ) :
    Measurable (caD (n := n) h) := by
  have ha := measurable_caPlus_aux n
  have hb := measurable_caMinus_aux n
  unfold caD caSlope
  exact ((ha.mul_const (Real.exp h)).sub (hb.mul_const (Real.exp (-h)))).div
    ((ha.mul_const (Real.exp h)).add (hb.mul_const (Real.exp (-h))))

public theorem caDMeas : Parisi.caDMeasStatement := by
  intro n h
  refine ⟨measurable_caD_aux n h, ?_⟩
  show Measurable (fun y : CaVec n => 1 - caD h y ^ 2)
  exact measurable_const.sub ((measurable_caD_aux n h).pow_const 2)

end Parisi.CavityApproximation.Proofs
