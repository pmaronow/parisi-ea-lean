module
public import Parisi.Gauge.Statements.Sampling

namespace Parisi.Gauge.Proofs

open MeasureTheory
open Parisi Parisi.Local

private theorem reflect_noise_reflect {V : Type} (a : Noise V) (σ : Spin V) (z : Noise V) :
    gaugeReflect a (gaugeNoise σ (gaugeReflect a z)) = gaugeNoise σ z := by
  funext j
  simp only [gaugeReflect, gaugeNoise, gaugeParity]
  split_ifs <;> ring

private theorem portDraw_reflect {V : Type} [Fintype V] [DecidableEq V] (a : Noise V)
    (hc : gaugeCharacters V) (hd : gaugeDictionary a) (τ : Spin V) (f : Noise V → ℝ)
    (z : Noise V) :
    gaugePortDraw a τ f (gaugeReflect a z) = gaugeDraw a (some τ) f z := by
  simp only [gaugePortDraw, gaugeDraw]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hc.2 σ (gaugeReflect a z), reflect_noise_reflect a σ z, (hd z).2.2 σ,
    (hd z).2.2 (spinProduct σ τ)]

private theorem portTest_reflect {V : Type} [Fintype V] [DecidableEq V] (a : Noise V)
    (hd : gaugeDictionary a) (hinv : Function.Involutive (gaugeReflect a)) (τ : Spin V)
    (f : Noise V → ℝ) (z : Noise V) :
    gaugePortTest a τ f (gaugeReflect a z) = gaugeLikelihood a (some τ) z * f z := by
  simp only [gaugePortTest, gaugeLikelihood, SpinGlass.twoReplicaPosteriorWeight]
  rw [hinv z, (hd z).2.2 (fun _ => true), (hd z).2.2 τ]
  rfl

public theorem GaugeTransport : Parisi.GaugeTransportStatement := by
  unfold GaugeTransportStatement
  intro V _ _ a hc hd hμ hinv hemb hmp
  rw [hμ] at hmp
  unfold gaugeTransport
  intro τ f
  refine ⟨?_, ?_, ?_⟩
  · rw [hμ]
    refine Eq.trans ?_ (hmp.integral_comp hemb (gaugePortDraw a τ f))
    congr 1
    funext z
    exact (portDraw_reflect a hc hd τ f z).symm
  · rw [hμ]
    refine Eq.trans ?_ (hmp.integral_comp hemb (gaugePortTest a τ f))
    congr 1
    funext z
    exact (portTest_reflect a hd hinv τ f z).symm
  · intro h
    rw [hμ] at h
    have hfun : gaugePortTest a τ f =
        (fun z => gaugeLikelihood a (some τ) z * f z) ∘ gaugeReflect a := by
      funext g
      have key := portTest_reflect a hd hinv τ f (gaugeReflect a g)
      rw [hinv g] at key
      exact key
    rw [hfun]
    exact (hmp.integrable_comp_emb hemb).mpr h

end Parisi.Gauge.Proofs
