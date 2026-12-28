module
public import Parisi.Sensitivity.Statements.Site
public import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Parisi.Sensitivity.Proofs

open MeasureTheory Filter Metric
open Parisi Parisi.Local

private theorem sensPin_mag_continuous {V : Type} [Fintype V] [DecidableEq V]
    (hMR : Parisi.SensMagRegularStatement) (p : Parameters) (K : Profile V) (i : V) (x : ℝ) :
    Continuous (fun z : Noise V => sensMag (amplitudes p K) (Sum.inl i) (sensPin p i x z)) :=
  (hMR V (amplitudes p K) (Sum.inl i)).1.comp
    (continuous_id.update (Sum.inl i) continuous_const)

private theorem sensPin_mag_norm_le {V : Type} [Fintype V] [DecidableEq V]
    (hMR : Parisi.SensMagRegularStatement) (p : Parameters) (K : Profile V) (i : V)
    (x : ℝ) (z : Noise V) :
    ‖sensMag (amplitudes p K) (Sum.inl i) (sensPin p i x z)‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact (hMR V (amplitudes p K) (Sum.inl i)).2.1 _

public theorem SensResponseStep : Parisi.SensResponseStepStatement := by
  unfold Parisi.SensResponseStepStatement Parisi.SensResponseStatement
  intro hLF hPD hMR hLI p V _ _ K hK i h
  have hfun : Parisi.Local.siteI p K i = fun x =>
      (∫ z, sensLog p K i x z ∂sensNoise V) -
        ∫ a, sensDeletedLog p K i a ∂sensNoise (Parisi.Local.Outside i) :=
    funext fun x => hLF p V K hK i x
  rw [hfun]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := sensNoise V) (F := fun x z => sensLog p K i x z)
    (F' := fun x z => sensMag (amplitudes p K) (Sum.inl i) (sensPin p i x z))
    (x₀ := h) (s := ball h 1) (bound := fun _ => (1 : ℝ))
    (ball_mem_nhds h one_pos)
    (Filter.Eventually.of_forall fun x => (hLI p V K i x).1.aestronglyMeasurable)
    (hLI p V K i h).2
    (sensPin_mag_continuous hMR p K i h).measurable.aestronglyMeasurable
    (ae_of_all _ fun z x _ => sensPin_mag_norm_le hMR p K i x z)
    (integrable_const 1)
    (ae_of_all _ fun z x _ => hPD p V K i z x)
  exact hd.2.sub_const _

end Parisi.Sensitivity.Proofs
