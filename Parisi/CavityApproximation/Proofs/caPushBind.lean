module
public import Parisi.CavityApproximation.Statements.Selection

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private theorem caPushBind_apply_set {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z]
    (μ : Measure X) (k : X → Measure Y) (l : X → Measure Z) (f : Y → Z) (g : X → X)
    (hk : Measurable k) (hl : Measurable l) (hf : Measurable f) (hg : Measurable g)
    (hinv : μ.map g = μ)
    (hae : ∀ᵐ x ∂μ, (k x).map f = l (g x))
    (s : Set Z) (hs : MeasurableSet s) :
    ((μ.bind k).map f) s = (μ.bind l) s := by
  have hm : Measurable (fun y => l y s) := (Measure.measurable_coe hs).comp hl
  have h1 : ∀ᵐ x ∂μ, k x (f ⁻¹' s) = l (g x) s := by
    filter_upwards [hae] with x hx
    rw [← hx, Measure.map_apply hf hs]
  rw [Measure.map_apply hf hs, Measure.bind_apply (hf hs) hk.aemeasurable,
    Measure.bind_apply hs hl.aemeasurable, lintegral_congr_ae h1]
  calc ∫⁻ x, l (g x) s ∂μ
      = ∫⁻ y, l y s ∂(μ.map g) := (lintegral_map hm hg).symm
    _ = ∫⁻ y, l y s ∂μ := by rw [hinv]

public theorem caPushBind : Parisi.caPushBindStatement := by
  intro X Y Z _ _ _ P k l f g hk hl hf hg hinv hae
  refine Measure.ext fun s hs => ?_
  exact caPushBind_apply_set P.toMeasure k l f g hk hl hf hg hinv hae s hs

end Parisi.CavityApproximation.Proofs
