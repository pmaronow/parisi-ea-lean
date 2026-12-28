module
public import Parisi.SingleTransfer.Statements.Variance

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Parisi.SingleTransfer.Proofs

private lemma gPDF_nonneg (x : ℝ) : 0 ≤ gaussianPDFReal 0 1 x :=
  gaussianPDFReal_nonneg 0 1 x

private lemma gPDF_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [gaussianPDFReal]

private lemma density_eq (I : Type) [Fintype I] (z : I → ℝ) :
    (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card I * Real.exp (-(∑ i, z i ^ 2) / 2) =
      ∏ i, gaussianPDFReal 0 1 (z i) := by
  have hsum : -(∑ i, z i ^ 2) / 2 = ∑ i, -(z i ^ 2) / 2 := by
    simp only [neg_div, Finset.sum_neg_distrib, Finset.sum_div]
  simp only [gPDF_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hsum, Real.exp_sum]

private lemma prod_nonneg' (I : Type) [Fintype I] (z : I → ℝ) :
    0 ≤ ∏ i, gaussianPDFReal 0 1 (z i) :=
  Finset.prod_nonneg fun i _ => gPDF_nonneg (z i)

private lemma prod_integrable (I : Type) [Fintype I] :
    Integrable (fun z : I → ℝ => ∏ i, gaussianPDFReal 0 1 (z i)) := by
  rw [volume_pi]
  exact Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 1)

private lemma box_integral (I : Type) [Fintype I] (s : I → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    ∫ z in Set.pi univ s, ∏ i, gaussianPDFReal 0 1 (z i) =
      ∏ i, ∫ x in s i, gaussianPDFReal 0 1 x := by
  have hpi : MeasurableSet (Set.pi univ s) := MeasurableSet.univ_pi hs
  rw [← integral_indicator hpi]
  have key : (Set.pi univ s).indicator (fun z : I → ℝ => ∏ i, gaussianPDFReal 0 1 (z i)) =
      fun z => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (z i) := by
    funext z
    by_cases h : ∀ i, z i ∈ s i
    · have hz : z ∈ Set.pi univ s := fun i _ => h i
      rw [indicator_of_mem hz]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i) _).symm
    · obtain ⟨i, hi⟩ := not_forall.mp h
      have hz : z ∉ Set.pi univ s := fun hz => hi (hz i (Set.mem_univ i))
      rw [indicator_of_notMem hz]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [key]
  refine (integral_fintype_prod_volume_eq_prod
    (fun i => (s i).indicator (gaussianPDFReal 0 1))).trans ?_
  exact Finset.prod_congr rfl fun i _ => integral_indicator (hs i)

private lemma pi_gauss_eq (I : Type) [Fintype I] :
    Measure.pi (fun _ : I => gaussianReal 0 1) =
      volume.withDensity (fun z : I → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  rw [← ofReal_integral_eq_lintegral_ofReal ((prod_integrable I).restrict)
    (ae_of_all _ fun z => prod_nonneg' I z)]
  rw [box_integral I s hs, ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg fun x => gPDF_nonneg x)]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

private lemma iid_eq_pi (I : Type) [Fintype I] :
    (Parisi.iid I).toMeasure = Measure.pi (fun _ : I => gaussianReal 0 1) := by
  unfold Parisi.iid
  rw [← Measure.infinitePi_eq_pi]
  rfl

public theorem StIidDensity : Parisi.StIidDensityStatement := by
  unfold Parisi.StIidDensityStatement
  intro I _
  refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card I, by positivity, ?_⟩
  have hfun : (fun z : I → ℝ => ENNReal.ofReal
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card I * Real.exp (-(∑ i, z i ^ 2) / 2))) =
      fun z : I → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i)) :=
    funext fun z => by rw [density_eq]
  rw [hfun, iid_eq_pi I]
  exact pi_gauss_eq I

end Parisi.SingleTransfer.Proofs
