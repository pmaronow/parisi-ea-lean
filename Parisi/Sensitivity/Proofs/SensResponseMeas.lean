module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

open MeasureTheory

private lemma sensNoise_isProb (V : Type) : IsProbabilityMeasure (Parisi.sensNoise V) :=
  (Parisi.iid (Parisi.Features V)).2

private lemma sensPin_continuous (p : Parisi.Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (i : V) : Continuous (fun q : ℝ × Parisi.Noise V => Parisi.sensPin p i q.1 q.2) := by
  unfold Parisi.sensPin
  exact continuous_snd.update (Sum.inl i : Parisi.Features V) (continuous_fst.div_const _)

private lemma sensMag_pin_continuous (p : Parisi.Parameters) (V : Type) [Fintype V]
    [DecidableEq V] (K : Parisi.Profile V) (i : V)
    (hc : Continuous (Parisi.sensMag (Parisi.amplitudes p K) (Sum.inl i : Parisi.Features V))) :
    Continuous (fun q : ℝ × Parisi.Noise V =>
      Parisi.sensMag (Parisi.amplitudes p K) (Sum.inl i : Parisi.Features V)
        (Parisi.sensPin p i q.1 q.2)) :=
  hc.comp (sensPin_continuous p V i)

public theorem SensResponseMeas : Parisi.SensResponseMeasStatement := by
  intro hMag p V _ _ K i
  have := sensNoise_isProb V
  have hc : Continuous (Parisi.sensMag (Parisi.amplitudes p K) (Sum.inl i : Parisi.Features V)) :=
    (hMag V (Parisi.amplitudes p K) (Sum.inl i)).1
  have hb : ∀ z, |Parisi.sensMag (Parisi.amplitudes p K) (Sum.inl i : Parisi.Features V) z| ≤ 1 :=
    (hMag V (Parisi.amplitudes p K) (Sum.inl i)).2.1
  have hsm : StronglyMeasurable (fun q : ℝ × Parisi.Noise V =>
      Parisi.sensMag (Parisi.amplitudes p K) (Sum.inl i : Parisi.Features V)
        (Parisi.sensPin p i q.1 q.2)) :=
    (sensMag_pin_continuous p V K i hc).measurable.stronglyMeasurable
  have hmeas : Measurable (fun h : ℝ => ∫ z,
      Parisi.sensMag (Parisi.amplitudes p K) (Sum.inl i : Parisi.Features V)
        (Parisi.sensPin p i h z) ∂Parisi.sensNoise V) :=
    (StronglyMeasurable.integral_prod_right' (ν := Parisi.sensNoise V) hsm).measurable
  refine ⟨hmeas, fun h => ?_⟩
  have hnorm : ∀ z, ‖Parisi.sensMag (Parisi.amplitudes p K) (Sum.inl i : Parisi.Features V)
      (Parisi.sensPin p i h z)‖ ≤ 1 := fun z => by
    rw [Real.norm_eq_abs]
    exact hb _
  have h1 := norm_integral_le_of_norm_le_const (μ := Parisi.sensNoise V) (C := 1)
    (ae_of_all _ hnorm)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  exact h1

end Parisi.Sensitivity.Proofs
