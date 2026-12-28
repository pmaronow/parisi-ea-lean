module
public import Parisi.AuxPath.Statements.Project
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma iid_toMeasure_eq_pi (I : Type) [Fintype I] :
    (Parisi.iid I).toMeasure = Measure.pi (fun _ : I => gaussianReal 0 1) := by
  have h : (Parisi.iid I).toMeasure =
      Measure.infinitePi (fun _ : I => gaussianReal 0 1) := rfl
  rw [h, Measure.infinitePi_eq_pi]

private lemma box_integral_eq (I : Type) [Fintype I] (s : I → Set ℝ) :
    ∫⁻ z in Set.univ.pi s, ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))
        ∂(volume : Measure (I → ℝ)) =
      ∏ i, ENNReal.ofReal (∫ x in s i, gaussianPDFReal 0 1 x) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  have hint : Integrable (fun z : I → ℝ => ∏ i, gaussianPDFReal 0 1 (z i))
      (Measure.pi fun i : I => (volume : Measure ℝ).restrict (s i)) :=
    Integrable.fintype_prod (f := fun _ x => gaussianPDFReal 0 1 x)
      (μ := fun i => (volume : Measure ℝ).restrict (s i))
      (fun i => (integrable_gaussianPDFReal 0 1).restrict)
  have hnn : (0 : (I → ℝ) → ℝ) ≤ᵐ[Measure.pi fun i : I => (volume : Measure ℝ).restrict (s i)]
      fun z : I → ℝ => ∏ i, gaussianPDFReal 0 1 (z i) :=
    ae_of_all _ fun z => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (z i)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hprod : ∫ z : I → ℝ, ∏ i, gaussianPDFReal 0 1 (z i)
      ∂(Measure.pi fun i : I => (volume : Measure ℝ).restrict (s i)) =
      ∏ i, ∫ x, gaussianPDFReal 0 1 x ∂((volume : Measure ℝ).restrict (s i)) :=
    integral_fintype_prod_eq_prod (fun _ x => gaussianPDFReal 0 1 x)
  rw [hprod, ENNReal.ofReal_prod_of_nonneg]
  intro i _
  exact integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x

private lemma pi_gaussian_eq_withDensity (I : Type) [Fintype I] :
    Measure.pi (fun _ : I => gaussianReal 0 1) =
      (volume : Measure (I → ℝ)).withDensity
        (fun z : I → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))) := by
  refine Measure.pi_eq (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), box_integral_eq I s]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero (s i)]

public theorem auxPathProjProduct : Parisi.auxPathProjProductStatement := by
  unfold Parisi.auxPathProjProductStatement
  intro I _
  rw [iid_toMeasure_eq_pi I, pi_gaussian_eq_withDensity I]

end Parisi.AuxPath.Proofs
