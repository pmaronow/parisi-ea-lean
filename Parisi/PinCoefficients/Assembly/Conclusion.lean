module
public import Parisi.PinCoefficients.Statements.Conclusion
public import Parisi.Core.Interface
public import Parisi.Spatial.Interface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
open MeasureTheory Filter
namespace Parisi
open Spatial PC Contracts

theorem PCScale_of_steps (scales : ScalesStatement) (gridRange : PCGridRangeStatement)
    (decay : PCDecayStatement) : PCScaleStatement := by
  intro p
  have h := (scales.2 1 zero_lt_one).1.eventually
    (eventually_ge_atTop (Real.exp (Real.rpow 4 (21/20:ℝ))))
  filter_upwards [h, gridRange p] with d hd hgrid
  intro b q hb hq
  have hlog : 0 ≤ Real.log d.val :=
    Real.log_nonneg (by exact_mod_cast d.property)
  have h4 : 4 ≤ Real.log d.val := by
    unfold scale logScale at hd
    rw [one_mul, Real.exp_le_exp] at hd
    exact (Real.rpow_le_rpow_iff (by positivity) hlog (by norm_num)).mp hd
  exact ⟨hgrid b hb, decay d q h4 ((Nat.cast_le.mpr hq).trans hb)⟩

theorem PCPenalty_of_steps (estimate : PCPenaltyExpStatement) (cubic : PCCubicStatement) :
    PCPenaltyStatement := by
  intro p b q hq
  by_cases hb : b = 0
  · simpa only [penalty, ite_eq_left hb] using (Real.exp_pos (rate p * (b:ℝ)^3)).le
  have h1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
  exact (estimate p b q hq h1).trans (Real.exp_le_exp.mpr
    (cubic p b q (by positivity) (Nat.cast_le.mpr hq) (by exact_mod_cast h1)))

theorem PCArithmetic_of_steps (estimate : PCPenaltyExpStatement) (cubic : PCCubicStatement)
    (absorb : PCAbsorbStatement) (cancel : PCCancelStatement) : PCArithmeticStatement := by
  intro p d b q M x hq hM
  exact cancel p d b q M x hM
    (absorb p b q hq (PCPenalty_of_steps estimate cubic p b q hq))

theorem PCCompare_of_integrated (integrated : PCIntegratedStatement) : PCCompareStatement := by
  intro p d L B F W q hF hW hq ht hd y hy hg
  have hi := (integrated p d L B F W hF hW).2
  have ha := (hi .auxiliary q hq y hy ht).2
  have ho := (hi .original q hq y hy ht).2
  have hM : 0 ≤ fourth W := Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _
  have hc := hg.trans (mul_le_mul_of_nonneg_left hd hM)
  rw [abs_le] at ha ho hc ⊢
  constructor <;> linarith only [ha.1, ha.2, ho.1, ho.2, hc.1, hc.2]

theorem PinCoefficients_of_bounds (grid : PCGridStatement) (integ : PCIntegratedStatement)
    (comparison : PCCompareStatement) (isolate : PCDifferenceBoundStatement)
    (scaleBound : PCScaleStatement) (arithmetic : PCArithmeticStatement) :
    PinCoefficientsStatement := by
  intro p
  have ht := p.ht
  have hγ := p.hγ
  refine ⟨finalRate p, by unfold finalRate rate; positivity, ?_⟩
  filter_upwards [grid p, scaleBound p] with d hg hs
  intro L B hb F α W hF hα hW μ h4
  have hw : weightOK B W := ⟨hW, h4⟩
  let q := ∑ x, α x
  have hM : 0 ≤ fourth W := Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _
  refine ⟨fun i => (integ p d L B F W hF hw).1 i α, ?_⟩
  obtain ⟨hsmall, hdecay⟩ := hs B.card q hb hα
  have hc := comparison p d L B F W q hF hw hα hsmall.1 hdecay
  have he := isolate B p d α B.card (coeffMean p .auxiliary B F W)
    (coeffMean p .original B F W) (fourth W * tau d ^ (q+1) * (1 + 2 * penalty p B.card q))
    hα (fun y hy => hc y hy (hg L B hb F W y hF hW h4 hy))
  exact arithmetic p d B.card q (fourth W)
    (coeffMean p .auxiliary B F W α - coeffMean p .original B F W α) hα hM he

end Parisi
