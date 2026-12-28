module
public import Parisi.Gauge.Statements.Measures
public import Parisi.Gauge.Assembly.Action

public section
open MeasureTheory
open scoped ENNReal
namespace Parisi

theorem GaugeMeasures_of_sampling (samples : GaugeSamplingStatement) (count : GaugeCountStatement)
    (norm : GaugeNormalizeStatement) (integrate : GaugeIntegrateStatement) :
    GaugeMeasuresStatement := by
  intro V _ _ a reg
  obtain ⟨one, test⟩ := samples V a reg
  refine ⟨one, fun t => ?_⟩
  have scale := count V a reg t
  have pos : 0 ≤ (2 : ℝ) ^ Fintype.card V := by positivity
  obtain ⟨hp, P, hP⟩ := norm V a reg t (by
    simpa only [mul_one] using (test t (fun _ => 1) (integrable_const _)).1.2)
  refine ⟨?_, hp, P, hP, ?_⟩
  · intro f hf
    obtain ⟨⟨hl, hr⟩, he⟩ := test t f hf
    obtain ⟨hi, hi'⟩ := integrate V a reg t f hr
    refine ⟨hl, ?_, ?_⟩
    · rw [scale]
      exact hi.smul_measure ENNReal.ofReal_ne_top
    · rw [scale, integral_smul_measure, ENNReal.toReal_ofReal pos, smul_eq_mul, hi']
      exact he
  · unfold gaugeNormalized at hP
    rw [scale, hP, smul_smul, ENNReal.ofReal_mul pos]

theorem GaugeCentering_of_odd (enc : GaugeEncodingStatement) (reflections : GaugeReflectionStatement)
    (transport : GaugeTransportStatement) (samples : GaugeSamplingStatement)
    (integrate : GaugeIntegrateStatement) (coordinate : GaugeCoordinateStatement)
    (odd : GaugeOddStatement) : GaugeCenteringStatement := by
  intro gauss V _ _ a reg τ P hp hP e he
  obtain ⟨hc, hd⟩ := enc V a
  obtain ⟨inv, emb, mp, _⟩ := reflections _ a
  have tr := transport V a hc hd (GaugeReference _) inv emb mp
  have hw := ((samples V a reg).2 (some τ) _ (coordinate gauss _ (Sum.inr e))).1.2
  obtain ⟨hi, hz⟩ := integrate V a reg (some τ) _ hw
  unfold gaugeNormalized at hP
  rw [hP] at hi hz
  rw [integral_smul_measure, ENNReal.toReal_ofReal hp.le, smul_eq_mul,
    odd V a hc tr τ e he hw] at hz
  exact ⟨(integrable_smul_measure (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp hi,
    (mul_eq_zero.mp hz).resolve_left hp.ne'⟩

end Parisi
