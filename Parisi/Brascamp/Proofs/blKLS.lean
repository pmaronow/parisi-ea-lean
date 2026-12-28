module
public import Parisi.Brascamp.Statements.Transport
public import Parisi.Vendor.BL.SpinGlassOrder.InverseHessianKLS
public import Mathlib.MeasureTheory.Function.L2Space

namespace Parisi.Brascamp.Proofs

open MeasureTheory

public theorem blKLS : Parisi.blKLSStatement := by
  intro I _ n e P U f hU hf hPD hZ0 hZ1 hT hf2 henergy
  unfold Parisi.varOf
  have hV : ContDiff ℝ 2 (U ∘ Parisi.blCoords e) :=
    (hU.comp (Parisi.blCoords e).contDiff).of_le (by norm_num)
  have hF1 : ContDiff ℝ 1 (f ∘ Parisi.blCoords e) :=
    (hf.comp (Parisi.blCoords e).contDiff).of_le (by norm_num)
  have hsq : Integrable ((fun x => f x ^ 2) ∘ Parisi.blCoords e)
      (SpinGlass.Internal.boltzmannLaw (U ∘ Parisi.blCoords e)) :=
    MeasurePreserving.integrable_comp_of_integrable (g := fun x => f x ^ 2) hT hf2
  have hMem : MemLp (f ∘ Parisi.blCoords e) 2
      (SpinGlass.Internal.boltzmannLaw (U ∘ Parisi.blCoords e)) :=
    (memLp_two_iff_integrable_sq (f := f ∘ Parisi.blCoords e)
      hF1.continuous.aestronglyMeasurable).2 hsq
  have h := SpinGlass.Internal.inverseHessianVariance_from_kls n (U ∘ Parisi.blCoords e)
    (f ∘ Parisi.blCoords e) hV hPD hZ0 hZ1 hF1 hMem henergy
  have emb : MeasurableEmbedding (Parisi.blCoords e) :=
    (Parisi.blCoords e).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have h1 : ∫ x, f x ^ 2 ∂P.toMeasure =
      ∫ x, (f ∘ Parisi.blCoords e) x ^ 2
        ∂(SpinGlass.Internal.boltzmannLaw (U ∘ Parisi.blCoords e)) :=
    (hT.integral_comp emb (fun y => f y ^ 2)).symm
  have h2 : ∫ x, f x ∂P.toMeasure =
      ∫ x, (f ∘ Parisi.blCoords e) x ∂(SpinGlass.Internal.boltzmannLaw (U ∘ Parisi.blCoords e)) :=
    (hT.integral_comp emb f).symm
  rw [h1, h2]
  exact h

end Parisi.Brascamp.Proofs
