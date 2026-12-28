module
public import Parisi.AuxPath.Statements.IPMark

namespace Parisi.AuxPath.Proofs

open MeasureTheory

public theorem auxPathIPRetained : Parisi.auxPathIPRetainedStatement := by
  unfold Parisi.auxPathIPRetainedStatement
  intro hQ hT d L Ω A _ _ _ P k z w H s F hm hF hreg hw
  unfold Parisi.AuxPath.IP.matched at hm
  obtain ⟨_, hk, _, hzm, _⟩ := hm
  unfold Parisi.AuxPath.IP.regular at hreg
  have hae : (fun p => ∫ a, Parisi.AuxPath.IP.terminalTest H s F (z p a)
      ∂OAI.IsingPerceptron.normalizeMass ((k p).withDensity (w p))) =ᵐ[P]
      (fun p => Parisi.AuxPath.IP.response k z H s F p) := by
    filter_upwards [hreg] with p hp
    obtain ⟨hint, hpos⟩ := hp
    have hkp : IsProbabilityMeasure (k p) := hk p
    have hzp : Measurable (z p) := hzm.of_uncurry_left
    have hw' : w p = fun a => Parisi.AuxPath.IP.densityFactor H s (z p a) := funext (hw p)
    rw [hw']
    exact hQ hT d L A (k p) (z p) hzp H s F hF hint hpos
  unfold Parisi.AuxPath.IP.retained
  exact integral_congr_ae hae

end Parisi.AuxPath.Proofs
