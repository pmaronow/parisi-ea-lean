module
public import Parisi.PinCoefficients.Statements.Basic

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory Parisi Parisi.Spatial

private lemma measurable_profileEnergy_fst {V β : Type} [Fintype V] [DecidableEq V]
    [MeasurableSpace β]
    (p : Parameters) (K : Profile V) (σ : Spin V) :
    Measurable (fun z : Noise V × β => profileEnergy p K z.1 σ) := by
  unfold profileEnergy amplitudeEnergy
  refine Finset.measurable_sum Finset.univ fun x _ => ?_
  exact (((measurable_pi_apply x).comp measurable_fst).const_mul _).mul_const _

public theorem PCAdditive : Parisi.PCAdditiveStatement := by
  intro hExtra p d L a σ
  have hlog : Measurable (fun e : Env d L => Real.log (extra a e.2 σ)) :=
    (hExtra d L a σ).comp measurable_snd |>.log
  exact (measurable_profileEnergy_fst p (torusK d L) σ).add hlog

end Parisi.PinCoefficients.Proofs
