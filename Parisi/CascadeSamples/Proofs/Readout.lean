module
public import Parisi.CascadeSamples.Statements.Sampling

namespace Parisi.CascadeSamples.Proofs

open MeasureTheory Parisi Parisi.Cascade

private theorem map_bind_eq_bind_map {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (m : Measure α) (F : α → Measure β) (g : β → γ)
    (hF : Measurable F) (hg : Measurable g) :
    (m.bind F).map g = m.bind fun a => (F a).map g := by
  have h1 : Measure.join (Measure.map (Measure.map g) (Measure.map F m)) =
      Measure.map g (Measure.join (Measure.map F m)) :=
    Measure.join_map_map hg (Measure.map F m)
  have h2 : (Measure.map F m).map (Measure.map g) =
      Measure.map (fun a => (F a).map g) m :=
    Measure.map_map (Measure.measurable_map g hg) hF
  unfold Measure.bind
  rw [← h1, h2]

private theorem measurable_readout_kernel {r : ℕ} (q : Fin (r+1) → UnitQ)
    (hrep : Measurable (replicas (X := Branches r)))
    (hleaf : Measurable (leafArray q)) :
    Measurable (fun w : Law (Branches r) => (replicas w).toMeasure.map (leafArray q)) :=
  (Measure.measurable_map (leafArray q) hleaf).comp
    (measurable_subtype_coe.comp hrep)

public theorem Readout : Parisi.CascadeSamples.ReadoutStatement := by
  intro r W q hrep hleaf
  have hF : Measurable (fun w : Law (Branches r) => (replicas w).toMeasure) :=
    measurable_subtype_coe.comp hrep
  exact ⟨measurable_readout_kernel q hrep hleaf,
    map_bind_eq_bind_map W.toMeasure (fun w => (replicas w).toMeasure) (leafArray q) hF hleaf⟩

end Parisi.CascadeSamples.Proofs
