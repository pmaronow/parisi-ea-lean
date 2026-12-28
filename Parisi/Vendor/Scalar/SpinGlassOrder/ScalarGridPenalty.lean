-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarTrialDensity
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section

namespace SpinGlass

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

noncomputable section

theorem integral_mul_cumulative (η : OrderParameter) :
    (∫ q in (0 : ℝ)..1, q * cumulative η q) = (1 - overlapMoment η 2) / 2 := by
  let J := Icc (0 : ℝ) 1
  let μ : Measure ℝ := volume.restrict J
  let ν : Measure J := (η : Measure (Icc (0 : ℝ) 1))
  have : IsFiniteMeasure μ := ⟨by simp [μ, J, Real.volume_Icc]⟩
  have : IsProbabilityMeasure ν := by
    dsimp [ν, J]
    infer_instance
  let upper : Set (ℝ × J) := {p | (p.2 : ℝ) ≤ p.1}
  let F : ℝ × J → ℝ := upper.indicator Prod.fst
  have hUpper : MeasurableSet upper := measurableSet_le
    (measurable_subtype_coe.comp measurable_snd) measurable_fst
  have hF : Measurable F := measurable_fst.indicator hUpper
  have hq : ∀ᵐ q ∂μ, q ∈ J := ae_restrict_mem measurableSet_Icc
  have hBound : ∀ᵐ p ∂μ.prod ν, ‖F p‖ ≤ 1 := by
    have hFirst : ∀ᵐ p ∂μ.prod ν, p.1 ∈ J :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hq
    filter_upwards [hFirst] with p hp
    unfold F
    by_cases h : p ∈ upper
    · rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg hp.1]
      exact hp.2
    · rw [indicator_of_notMem h, norm_zero]
      norm_num
  have hInt : Integrable F (μ.prod ν) := Integrable.of_bound hF.aestronglyMeasurable 1 hBound
  have hInner (q : ℝ) : (∫ s : J, F (q, s) ∂ν) = q * cumulative η q := by
    let A : Set J := {s | (s : ℝ) ≤ q}
    have hA : MeasurableSet A := measurableSet_le measurable_subtype_coe measurable_const
    have heq : (fun s : J ↦ F (q, s)) = A.indicator (fun _ ↦ q) := by
      funext s
      by_cases h : (s : ℝ) ≤ q <;> simp [F, upper, A, h]
    rw [heq, integral_indicator_const _ hA]
    simp only [cumulative, A, ν, J, measureReal_def, smul_eq_mul, mul_comm]
  have hSwapped (s : J) : (∫ q, F (q, s) ∂μ) = (1 - (s : ℝ) ^ 2) / 2 := by
    have h0 : 0 ≤ (s : ℝ) := s.property.1
    have h1 : (s : ℝ) ≤ 1 := s.property.2
    have heq : (fun q : ℝ ↦ F (q, s)) = (Ici (s : ℝ)).indicator id := by
      funext q
      by_cases h : (s : ℝ) ≤ q <;> simp [F, upper, Set.mem_Ici, h]
    have hSet : Ici (s : ℝ) ∩ J = Icc (s : ℝ) 1 := by
      ext q
      change ((s : ℝ) ≤ q ∧ 0 ≤ q ∧ q ≤ 1) ↔ ((s : ℝ) ≤ q ∧ q ≤ 1)
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h0.trans h.1, h.2⟩⟩
    rw [heq, integral_indicator measurableSet_Ici]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Ici, hSet]
    change (∫ q in Icc (s : ℝ) 1, q) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1, integral_id]
    norm_num
  have hSq : Integrable (fun s : J ↦ (s : ℝ) ^ 2) ν := by
    have hMeas : Measurable (fun s : J ↦ (s : ℝ) ^ 2) := measurable_subtype_coe.pow_const 2
    apply Integrable.of_bound hMeas.aestronglyMeasurable 1
    refine ae_of_all _ fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ s.property.1 s.property.2
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
  change (∫ q, q * cumulative η q ∂μ) = _
  calc
    _ = ∫ q, (∫ s : J, F (q, s) ∂ν) ∂μ := by simp only [hInner]
    _ = ∫ s : J, (∫ q, F (q, s) ∂μ) ∂ν := integral_integral_swap hInt
    _ = _ := by
      simp_rw [hSwapped]
      rw [integral_div, integral_sub (integrable_const _) hSq, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rfl

theorem gridFunctional_eq_averagedScalarFunctional {t : ℝ} {U : OrderParameter → ℝ → ℝ}
    (hU : IsFixedFieldGridExtension t U) (γ : ℝ) (η : OrderParameter) (q : List ℝ)
    (hq : IsTrialGrid η q) :
    gridFunctional t γ η q = averagedScalarFunctional t γ U η := by
  unfold gridFunctional averagedScalarFunctional
  simp only [← hU.2 η q hq, integral_mul_cumulative]
  ring

theorem finiteGridTrial_eq_secondMoment_penalty {V : Type} [Fintype V]
    (M : Bond V → ℝ) (c γ : ℝ) (η : OrderParameter) (levels : List ℝ) :
    finiteGridTrial M c γ η levels =
      (∫ ω, finiteGridValue (fun e ↦ ω (.inl e)) c η levels (fun i ↦ fieldValue ω i)
        ∂gridDisorderLaw M γ) / Fintype.card V - c / 4 * (1 - overlapMoment η 2) := by
  unfold finiteGridTrial
  rw [integral_mul_cumulative]
  ring

theorem continuous_overlapMoment (k : ℕ) : Continuous (fun η : OrderParameter ↦ overlapMoment η k) := by
  let test : BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, continuous_subtype_val.pow k⟩
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction test

theorem fixedFieldGridExtension_gaussianAverage {t : ℝ} {U : OrderParameter → ℝ → ℝ}
    (hU : IsFixedFieldGridExtension t U) (hLip : ∀ η, LipschitzWith 1 (U η)) (γ : ℝ) :
    (∀ η, Integrable (fun z ↦ U η (Real.sqrt γ * z)) standardNormal) ∧
      Continuous (fun η ↦ ∫ z, U η (Real.sqrt γ * z) ∂standardNormal) := by
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  have hCompact : IsCompact (univ : Set OrderParameter) := isCompact_univ
  obtain ⟨C, hC⟩ := (hCompact.image (hU.1 0).abs).bddAbove
  have h0 (η : OrderParameter) : |U η 0| ≤ C := hC ⟨η, mem_univ η, rfl⟩
  let bound (z : ℝ) := C + Real.sqrt γ * |z|
  have hAbs : Integrable (fun z : ℝ ↦ |z|) standardNormal := by
    have hz : Integrable id standardNormal := by
      change Integrable id (gaussianReal 0 1)
      exact memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
    simpa only [id_eq] using hz.abs
  have hI : Integrable bound standardNormal :=
    (integrable_const C).add (hAbs.const_mul (Real.sqrt γ))
  have hMeas (η : OrderParameter) :
      AEStronglyMeasurable (fun z ↦ U η (Real.sqrt γ * z)) standardNormal :=
    ((hLip η).continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hBound (η : OrderParameter) (z : ℝ) : ‖U η (Real.sqrt γ * z)‖ ≤ bound z := by
    have h := (hLip η).dist_le_mul (Real.sqrt γ * z) 0
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_zero, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg γ)] at h
    rw [Real.norm_eq_abs, ← sub_add_cancel (U η (Real.sqrt γ * z)) (U η 0)]
    exact (abs_add_le _ _).trans ((add_le_add h (h0 η)).trans_eq (add_comm _ _))
  refine ⟨fun η ↦ hI.mono' (hMeas η) (ae_of_all _ (hBound η)), ?_⟩
  exact continuous_of_dominated hMeas (fun η ↦ ae_of_all _ (hBound η)) hI
    (ae_of_all _ fun z ↦ hU.1 (Real.sqrt γ * z))

theorem scalarGridConstruction_of_fixedFieldExtension {t : ℝ} {U : OrderParameter → ℝ → ℝ}
    (hU : IsFixedFieldGridExtension t U) (hLip : ∀ η, LipschitzWith 1 (U η)) :
    ScalarGridConstruction t U := by
  refine ⟨hU, fun γ η ↦ (fixedFieldGridExtension_gaussianAverage hU hLip γ).1 η, ?_⟩
  intro γ _
  refine ⟨?_, fun η q hq ↦ (gridFunctional_eq_averagedScalarFunctional hU γ η q hq).symm⟩
  unfold averagedScalarFunctional
  exact (fixedFieldGridExtension_gaussianAverage hU hLip γ).2.sub
    (continuous_const.mul (continuous_const.sub (continuous_overlapMoment 2)))

end

end SpinGlass
