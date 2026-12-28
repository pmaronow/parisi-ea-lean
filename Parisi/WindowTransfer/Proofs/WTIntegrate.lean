module
public import Parisi.WindowTransfer.Statements.Bound

namespace Parisi.WindowTransfer.Proofs

open MeasureTheory

private theorem wt_integrable_of_continuous {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] (h : C(X, ℝ)) :
    Integrable h ν :=
  Continuous.integrable_of_hasCompactSupport h.continuous (HasCompactSupport.of_compactSpace _)

private theorem wt_integral_affine {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {I : Type} [Fintype I] (e : I → C(X, ℝ)) (ε C : ℝ) :
    ∫ x, (ε + C * ∑ s, e s x) ∂ν = ε + C * ∑ s, ∫ x, e s x ∂ν := by
  have he : ∀ s, Integrable (fun x => e s x) ν := fun s => wt_integrable_of_continuous ν (e s)
  have hsum : Integrable (fun x => ∑ s ∈ Finset.univ, e s x) ν :=
    integrable_finsetSum Finset.univ (fun s _ => he s)
  rw [integral_add (integrable_const ε) (hsum.const_mul C), integral_const_mul,
    integral_finsetSum Finset.univ (fun s _ => he s), integral_const]
  simp

public theorem WTIntegrate : Parisi.WTIntegrateStatement := by
  intro X _ _ _ _ μ I _ f g e ε C h
  have hf : MeasureTheory.Integrable f μ.toMeasure :=
    wt_integrable_of_continuous μ.toMeasure f
  have hg : MeasureTheory.Integrable g μ.toMeasure :=
    wt_integrable_of_continuous μ.toMeasure g
  have he : ∀ s, MeasureTheory.Integrable (fun x => e s x) μ.toMeasure :=
    fun s => wt_integrable_of_continuous μ.toMeasure (e s)
  have hsum : MeasureTheory.Integrable (fun x => ∑ s ∈ Finset.univ, e s x) μ.toMeasure :=
    MeasureTheory.integrable_finsetSum Finset.univ (fun s _ => he s)
  have hbound : MeasureTheory.Integrable (fun x => ε + C * ∑ s ∈ Finset.univ, e s x)
      μ.toMeasure :=
    (MeasureTheory.integrable_const ε).add (hsum.const_mul C)
  have hdiff : MeasureTheory.Integrable (fun x => |f x - g x|) μ.toMeasure :=
    (hf.sub hg).abs
  calc |(∫ x, f x ∂μ.toMeasure) - ∫ x, g x ∂μ.toMeasure|
      = |∫ x, (f x - g x) ∂μ.toMeasure| := by
        rw [MeasureTheory.integral_sub hf hg]
    _ ≤ ∫ x, |f x - g x| ∂μ.toMeasure := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ x, (ε + C * ∑ s, e s x) ∂μ.toMeasure :=
        MeasureTheory.integral_mono hdiff hbound (fun x => h x)
    _ = ε + C * ∑ s, ∫ x, e s x ∂μ.toMeasure := wt_integral_affine μ.toMeasure e ε C

end Parisi.WindowTransfer.Proofs
