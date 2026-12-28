module
public import Parisi.GuerraFinite.Statements.Cuts

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory

private lemma cutLaw_integral_finset {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] (s : Finset X) (f : X → ℝ) :
    ∫ x, f x ∂(Parisi.gfCutLaw ν s) =
      ∑ x ∈ s, (ν.real {x} / ν.real (s : Set X)) * f x := by
  unfold Parisi.gfCutLaw
  rw [integral_smul_measure, setIntegral_finset s IntegrableOn.finset,
    ENNReal.toReal_inv, ← measureReal_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [smul_eq_mul]
  ring

private lemma cutLaw_integral_subtype {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] (s : Finset X) (f : X → ℝ) :
    ∫ x, f x ∂(Parisi.gfCutLaw ν s) = ∑ i : s, Parisi.gfCutMass ν s i * f i.val := by
  rw [cutLaw_integral_finset]
  exact (Finset.sum_coe_sort s (fun x => (ν.real {x} / ν.real (s : Set X)) * f x)).symm

private lemma cutLaw_isProbability {X : Type} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (s : Finset X) (hs : ν (s : Set X) ≠ 0) :
    IsProbabilityMeasure (Parisi.gfCutLaw ν s) := by
  refine ⟨?_⟩
  unfold Parisi.gfCutLaw
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hs (measure_ne_top ν _)]

public theorem GFCutIntegral : Parisi.GFCutIntegralStatement := by
  unfold Parisi.GFCutIntegralStatement
  intro X _ _ ν _ s hs
  have hprob : IsProbabilityMeasure (Parisi.gfCutLaw ν s) := cutLaw_isProbability ν s hs
  refine ⟨hprob, ?_, ?_, ?_⟩
  · intro i
    unfold Parisi.gfCutMass
    exact div_nonneg measureReal_nonneg measureReal_nonneg
  · have h1 : ∫ x, (1 : ℝ) ∂(Parisi.gfCutLaw ν s) = 1 := by simp
    have h2 := cutLaw_integral_subtype ν s (fun _ => (1 : ℝ))
    simp only [mul_one] at h2
    rw [← h2]
    exact h1
  · intro f
    exact cutLaw_integral_subtype ν s f

end Parisi.GuerraFinite.Proofs
