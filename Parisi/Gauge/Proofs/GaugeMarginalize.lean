module
public import Parisi.Gauge.Statements.Sampling

namespace Parisi.Gauge.Proofs

open MeasureTheory

public theorem GaugeMarginalize : Parisi.GaugeMarginalizeStatement := by
  intro V _i₁ _i₂ a hsum f hint heq
  unfold Parisi.gaugeSumIdentities at hsum
  obtain ⟨hD, hL⟩ := hsum
  unfold Parisi.gaugeSampleEq
  calc (∫ z, Parisi.gaugeDraw a none f z ∂(Parisi.iid (Parisi.Features V)).toMeasure)
      = ∫ z, ∑ τ, Parisi.gaugeDraw a (some τ) f z ∂(Parisi.iid (Parisi.Features V)).toMeasure := by
        congr 1
        funext z
        exact (hD f z).symm
    _ = ∑ τ, ∫ z, Parisi.gaugeDraw a (some τ) f z ∂(Parisi.iid (Parisi.Features V)).toMeasure :=
        integral_finsetSum _ (fun τ _ => (hint τ).1)
    _ = ∑ τ, 2 ^ Fintype.card V *
          ∫ z, Parisi.gaugeLikelihood a (some τ) z * f z ∂(Parisi.iid (Parisi.Features V)).toMeasure :=
        Finset.sum_congr rfl (fun τ _ => heq τ)
    _ = 2 ^ Fintype.card V *
          ∑ τ, ∫ z, Parisi.gaugeLikelihood a (some τ) z * f z ∂(Parisi.iid (Parisi.Features V)).toMeasure := by
        rw [Finset.mul_sum]
    _ = 2 ^ Fintype.card V *
          ∫ z, ∑ τ, Parisi.gaugeLikelihood a (some τ) z * f z ∂(Parisi.iid (Parisi.Features V)).toMeasure := by
        rw [integral_finsetSum _ (fun τ _ => (hint τ).2)]
    _ = 2 ^ Fintype.card V *
          ∫ z, Parisi.gaugeLikelihood a none z * f z ∂(Parisi.iid (Parisi.Features V)).toMeasure := by
        have hfun : (fun z => ∑ τ, Parisi.gaugeLikelihood a (some τ) z * f z) =
            fun z => Parisi.gaugeLikelihood a none z * f z :=
          funext fun z => by rw [← Finset.sum_mul, hL z]
        rw [hfun]

end Parisi.Gauge.Proofs
