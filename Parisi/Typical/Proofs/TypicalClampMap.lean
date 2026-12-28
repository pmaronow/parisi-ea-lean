module
public import Parisi.Typical.Statements.Mixture

namespace Parisi.Typical.Proofs

open MeasureTheory
open Parisi Parisi.Local Parisi.Typical

private lemma clampMap_map_map {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] (P : Law X) (f : X → Y) (g : Y → Z)
    (h : X → W) (k : W → Z) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hk : Measurable k) (e : ∀ x, g (f x) = k (h x)) :
    (P.map f).map g = (P.map h).map k := by
  apply ProbabilityMeasure.toMeasure_injective
  have hc : g ∘ f = k ∘ h := funext e
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hg hf, Measure.map_map hk hh, hc]

private lemma clampMap_marginal_enclose (C : Radius)
    (hdiag : ∀ R : Arr, ∀ i j, (enclose C R i j).val = (R i j).val) (R : Arr) :
    marginal (enclose C R) = clamp (R 0 1).val := by
  unfold marginal
  rw [hdiag R 0 1]

public theorem TypicalClampMap : Parisi.TypicalClampMapStatement := by
  unfold Parisi.TypicalClampMapStatement
  intro C P henc hdiag hmarg
  have hf : Measurable (enclose C) := henc.measurable
  have hg : Measurable (marginal (c := C.val)) := hmarg.measurable
  have hh : Measurable (fun R : Arr => R 0 1) :=
    (measurable_pi_apply 1).comp (measurable_pi_apply 0)
  have hk : Measurable (fun z : Signed => clamp z.val) :=
    (continuous_projIcc.comp continuous_subtype_val).measurable
  exact clampMap_map_map P (enclose C) (marginal (c := C.val)) (fun R : Arr => R 0 1)
    (fun z : Signed => clamp z.val) hf hg hh hk (fun R => clampMap_marginal_enclose C hdiag R)

end Parisi.Typical.Proofs
