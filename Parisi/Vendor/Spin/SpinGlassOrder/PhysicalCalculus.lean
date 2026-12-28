-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.GaussianCalculus
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical Topology

noncomputable section

local instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

local instance {I : Type} [Fintype I] : IsProbabilityMeasure (standardGaussianVector I) := by
  unfold standardGaussianVector
  infer_instance

section SignedTilt

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

def signedTiltPartition (base test : Ω → ℝ) (x : ℝ) : ℝ :=
  ∑ σ, Real.exp (base σ + x * test σ)

private def signedTiltNumerator (base test : Ω → ℝ) (x : ℝ) : ℝ :=
  ∑ σ, Real.exp (base σ + x * test σ) * test σ

def signedTiltMean (base test : Ω → ℝ) (x : ℝ) : ℝ :=
  (∑ σ, Real.exp (base σ + x * test σ) * test σ) / signedTiltPartition base test x

private theorem signedTiltPartition_pos (base test : Ω → ℝ) (x : ℝ) :
    0 < signedTiltPartition base test x := by
  unfold signedTiltPartition
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private theorem hasDerivAt_signedTiltWeight (base test x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (base + y * test)) (Real.exp (base + x * test) * test) x := by
  simpa only [id_eq, one_mul] using (((hasDerivAt_id x).mul_const test).const_add base).exp

omit [Nonempty Ω] in
private theorem hasDerivAt_signedTiltPartition (base test : Ω → ℝ) (x : ℝ) :
    HasDerivAt (signedTiltPartition base test) (signedTiltNumerator base test x) x := by
  unfold signedTiltPartition signedTiltNumerator
  exact HasDerivAt.fun_sum (fun σ _ ↦ hasDerivAt_signedTiltWeight (base σ) (test σ) x)

omit [Nonempty Ω] in
private theorem hasDerivAt_signedTiltNumerator (base test : Ω → ℝ) (x : ℝ)
    (hTest : ∀ σ, (test σ) ^ 2 = 1) :
    HasDerivAt (signedTiltNumerator base test) (signedTiltPartition base test x) x := by
  unfold signedTiltPartition signedTiltNumerator
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset Ω)) fun σ _ ↦
    (hasDerivAt_signedTiltWeight (base σ) (test σ) x).mul_const (test σ)
  simpa only [mul_assoc, ← sq, hTest, mul_one] using hd

theorem hasDerivAt_signedTiltLogPartition (base test : Ω → ℝ) (x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (signedTiltPartition base test y)) (signedTiltMean base test x) x := by
  exact (hasDerivAt_signedTiltPartition base test x).log (signedTiltPartition_pos base test x).ne'

theorem hasDerivAt_signedTiltMean (base test : Ω → ℝ) (x : ℝ)
    (hTest : ∀ σ, (test σ) ^ 2 = 1) :
    HasDerivAt (signedTiltMean base test) (1 - (signedTiltMean base test x) ^ 2) x := by
  have hz := (signedTiltPartition_pos base test x).ne'
  have hd := (hasDerivAt_signedTiltNumerator base test x hTest).div
    (hasDerivAt_signedTiltPartition base test x) hz
  convert hd using 1
  · rfl
  · change 1 - (signedTiltNumerator base test x / signedTiltPartition base test x) ^ 2 = _
    field_simp [hz]

theorem abs_signedTiltMean_le_one (base test : Ω → ℝ) (x : ℝ)
    (hTest : ∀ σ, (test σ) ^ 2 = 1) : |signedTiltMean base test x| ≤ 1 := by
  have hAbs (σ : Ω) : |test σ| = 1 := by
    have h := abs_nonneg (test σ)
    nlinarith [sq_abs (test σ), hTest σ]
  rw [signedTiltMean, abs_div, abs_of_pos (signedTiltPartition_pos base test x),
    div_le_one (signedTiltPartition_pos base test x)]
  calc
    _ ≤ ∑ σ, |Real.exp (base σ + x * test σ) * test σ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [abs_mul, abs_of_pos (Real.exp_pos _), hAbs, signedTiltPartition]

theorem hasDerivWithinAt_signedTiltGaussianVariance (base test : Ω → ℝ)
    (hTest : ∀ σ, (test σ) ^ 2 = 1) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (fun u ↦ scalarGaussianHeat
        (fun x ↦ Real.log (signedTiltPartition base test x)) u 0)
      ((1 - scalarGaussianHeat (fun x ↦ (signedTiltMean base test x) ^ 2) v 0) / 2)
      (Ici 0) v := by
  let f (x : ℝ) := Real.log (signedTiltPartition base test x)
  have hf (x : ℝ) := hasDerivAt_signedTiltLogPartition base test x
  have hm (x : ℝ) := hasDerivAt_signedTiltMean base test x hTest
  have hf₁ : deriv f = signedTiltMean base test := funext fun x ↦ (hf x).deriv
  have hf₂ : deriv (deriv f) = fun x ↦ 1 - (signedTiltMean base test x) ^ 2 := by
    rw [hf₁]
    exact funext fun x ↦ (hm x).deriv
  have hc : Continuous (signedTiltMean base test) :=
    continuous_iff_continuousAt.2 fun x ↦ (hm x).continuousAt
  have hvalu : ∀ x, (signedTiltMean base test x) ^ 2 ≤ 1 := fun x ↦ by
    have hh := abs_signedTiltMean_le_one base test x hTest
    nlinarith [sq_abs (signedTiltMean base test x), abs_nonneg (signedTiltMean base test x)]
  have hbound : ∀ x, |deriv (deriv f) x| ≤ (1 : ℝ) := by
    rw [hf₂]
    intro x
    rw [abs_of_nonneg (sub_nonneg.mpr (hvalu x))]
    linarith [sq_nonneg (signedTiltMean base test x)]
  have hheat := hasDerivWithinAt_scalarGaussianHeat_variance
    (show Differentiable ℝ f from fun x ↦ (hf x).differentiableAt)
    (by rw [hf₁]; exact fun x ↦ (hm x).differentiableAt)
    (by rw [hf₂]; fun_prop)
    (by rw [hf₁]; exact fun x ↦ abs_signedTiltMean_le_one base test x hTest) hbound 0 hv
  rw [hf₂] at hheat
  have hsquare : Integrable (fun z ↦ (signedTiltMean base test (0 + Real.sqrt v * z)) ^ 2)
      standardNormal := by
    apply Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    exact ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (signedTiltMean base test (0 + Real.sqrt v * z)))]
      exact hvalu (0 + Real.sqrt v * z)
  unfold scalarGaussianHeat at hheat ⊢
  rw [integral_sub (integrable_const _) hsquare, integral_const, probReal_univ, smul_eq_mul, one_mul] at hheat
  exact hheat

end SignedTilt

theorem hasDerivWithinAt_integral_of_boundedDerivatives {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F F' : ℝ → Ω → ℝ} {C x : ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hx : x ∈ s) (hF : ∀ u ∈ s, Integrable (F u) μ)
    (hD : ∀ u ∈ s, ∀ z, HasDerivWithinAt (fun v ↦ F v z) (F' u z) s u)
    (hbound : ∀ u ∈ s, ∀ z, ‖F' u z‖ ≤ C) :
    HasDerivWithinAt (fun u ↦ ∫ z, F u z ∂μ) (∫ z, F' x z ∂μ) s x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let H (u : ℝ) (z : Ω) := slope (fun v ↦ F v z) x u
  have hmember : ∀ᶠ u in 𝓝[s \ {x}] x, u ∈ s \ {x} := self_mem_nhdsWithin
  have hMeas : ∀ᶠ u in 𝓝[s \ {x}] x, AEStronglyMeasurable (H u) μ := by
    filter_upwards [hmember] with u hu
    have hint := ((hF u hu.1).sub (hF x hx)).div_const (u - x)
    simpa only [H, slope_def_field, Pi.sub_apply] using hint.aestronglyMeasurable
  have hDom : ∀ᶠ u in 𝓝[s \ {x}] x, ∀ᵐ z ∂μ, ‖H u z‖ ≤ C := by
    filter_upwards [hmember] with u hu
    apply ae_of_all
    intro z
    have hu' : u ≠ x := fun h ↦ hu.2 (mem_singleton_iff.2 h)
    have hSlope := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v ↦ F v z) (f' := fun v ↦ F' v z)
      (fun v hv ↦ hD v hv z) (fun v hv ↦ hbound v hv z) hs hx hu.1
    change ‖slope (fun v ↦ F v z) x u‖ ≤ C
    rw [slope_def_field, Real.norm_eq_abs, abs_div]
    exact (div_le_iff₀ (abs_pos.2 (sub_ne_zero.mpr hu'))).2 (by
      simpa only [Real.norm_eq_abs] using hSlope)
  have hLim : ∀ᵐ z ∂μ, Tendsto (fun u ↦ H u z) (𝓝[s \ {x}] x) (𝓝 (F' x z)) :=
    ae_of_all _ fun z ↦ hasDerivWithinAt_iff_tendsto_slope.1 (hD x hx z)
  have hI := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    hMeas hDom (integrable_const _) hLim
  refine hI.congr' ?_
  filter_upwards [hmember] with u hu
  simp only [H, slope_def_field, integral_div, integral_sub (hF u hu.1) (hF x hx)]

section Monomials

variable {S I : Type} [Fintype S] [Fintype I]

omit [Fintype S] [Fintype I] in

theorem spinMonomial_sq (sites : I → Finset S) (i : I) (σ : Config S) :
    (spinMonomial sites i σ) ^ 2 = 1 := by
  unfold spinMonomial
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro x _
  unfold spin
  split <;> norm_num

omit [Fintype S] [Fintype I] in
theorem abs_spinMonomial (sites : I → Finset S) (i : I) (σ : Config S) :
    |spinMonomial sites i σ| = 1 := by
  nlinarith [sq_abs (spinMonomial sites i σ), spinMonomial_sq sites i σ,
    abs_nonneg (spinMonomial sites i σ)]

omit [Fintype S] in
private theorem abs_monomialExponent_le (sites : I → Finset S) (v g : I → ℝ) (σ : Config S) :
    |monomialExponent sites v g σ| ≤ ∑ i, |Real.sqrt (v i) * g i| := by
  unfold monomialExponent
  calc
    _ ≤ ∑ i, |Real.sqrt (v i) * g i * spinMonomial sites i σ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [abs_mul, abs_spinMonomial]

private theorem abs_monomialLogPartition_le (sites : I → Finset S) (v g : I → ℝ) :
    |Real.log (monomialPartition sites v g)| ≤
      Real.log (Fintype.card (Config S) : ℝ) + ∑ i, |Real.sqrt (v i) * g i| := by
  let R := ∑ i, |Real.sqrt (v i) * g i|
  let N : ℝ := Fintype.card (Config S)
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card (Config S) : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := Config S))
  have hlogN := Real.log_nonneg hN
  have hbound (σ : Config S) : |monomialExponent sites v g σ| ≤ R := abs_monomialExponent_le sites v g σ
  have hZupper : monomialPartition sites v g ≤ N * Real.exp R := by
    unfold monomialPartition
    calc
      _ ≤ ∑ _ : Config S, Real.exp R := Finset.sum_le_sum fun σ _ ↦
        Real.exp_le_exp.2 ((le_abs_self _).trans (hbound σ))
      _ = _ := by simp [N, nsmul_eq_mul]
  have hZlower : Real.exp (-R) ≤ monomialPartition sites v g := by
    let σ : Config S := fun _ ↦ true
    calc
      _ ≤ Real.exp (monomialExponent sites v g σ) :=
        Real.exp_le_exp.2 (le_trans (neg_le_neg (hbound σ)) (neg_abs_le _))
      _ ≤ _ := Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ)
  have hZpos := monomialPartition_pos sites v g
  have hu := Real.log_le_log hZpos hZupper
  rw [Real.log_mul (by positivity : N ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at hu
  have hl := Real.log_le_log (Real.exp_pos _) hZlower
  rw [Real.log_exp] at hl
  apply abs_le.2
  constructor <;> linarith

theorem integrable_monomialLogPartition (sites : I → Finset S) (v : I → ℝ) :
    Integrable (fun g ↦ Real.log (monomialPartition sites v g)) (standardGaussianVector I) := by
  have h1 : Integrable (fun g : I → ℝ ↦ ∑ i, |Real.sqrt (v i) * g i|) (standardGaussianVector I) := by
    apply integrable_finsetSum
    intro i _
    have hAbs : Integrable (fun z : ℝ ↦ |z|) standardNormal := by
      have h := memLp_one_iff_integrable.1 (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
      simpa only [standardNormal, id_eq, Real.norm_eq_abs] using h.norm
    have hEval : MeasurePreserving (fun g : I → ℝ ↦ g i) (standardGaussianVector I) standardNormal :=
      measurePreserving_eval (μ := fun _ : I ↦ standardNormal) i
    have hi := (hEval.integrable_comp_of_integrable hAbs).const_mul |Real.sqrt (v i)|
    simpa only [Function.comp_def, abs_mul] using hi
  refine ((integrable_const (Real.log (Fintype.card (Config S) : ℝ))).add h1).mono'
    ?_ (ae_of_all _ fun g ↦ ?_)
  · have hc : Continuous (monomialPartition sites v) := by
      unfold monomialPartition monomialExponent
      fun_prop
    exact (hc.log (fun g ↦ (monomialPartition_pos sites v g).ne')).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_monomialLogPartition_le sites v g

end Monomials

section CoordinateSplit

variable {I : Type} [Fintype I]

def gaussianCoordinateSplit (i : I) : (I → ℝ) ≃ᵐ ℝ × ({j : I // j ≠ i} → ℝ) where
  toEquiv := Equiv.funSplitAt i ℝ
  measurable_toFun := (measurable_pi_apply i).prodMk <| measurable_pi_iff.2 fun j ↦
    measurable_pi_apply (j : I)
  measurable_invFun := measurable_pi_iff.2 fun j ↦ by
    by_cases h : j = i
    · subst j
      simpa [Equiv.funSplitAt, Equiv.piSplitAt] using
        (measurable_fst : Measurable (Prod.fst : ℝ × ({j : I // j ≠ i} → ℝ) → ℝ))
    · simpa [Equiv.funSplitAt, Equiv.piSplitAt, h, Function.comp_def] using
        (measurable_pi_apply (⟨j, h⟩ : {j : I // j ≠ i})).comp measurable_snd

omit [Fintype I] in
theorem gaussianCoordinateSplit_symm_self (i : I) (p : ℝ × ({j : I // j ≠ i} → ℝ)) :
    (gaussianCoordinateSplit i).symm p i = p.1 := by
  simp [gaussianCoordinateSplit, Equiv.funSplitAt, Equiv.piSplitAt]

omit [Fintype I] in
private theorem gaussianCoordinateSplit_symm_other (i : I) (p : ℝ × ({j : I // j ≠ i} → ℝ))
    (j : {j : I // j ≠ i}) : (gaussianCoordinateSplit i).symm p j = p.2 j := by
  simp [gaussianCoordinateSplit, Equiv.funSplitAt, Equiv.piSplitAt, j.property]

private theorem gaussianCoordinateSplit_preserving (i : I) :
    MeasurePreserving (gaussianCoordinateSplit i).symm
      (standardNormal.prod (standardGaussianVector {j : I // j ≠ i})) (standardGaussianVector I) := by
  refine ⟨(gaussianCoordinateSplit i).symm.measurable, ?_⟩
  unfold standardGaussianVector
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (gaussianCoordinateSplit i).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (gaussianCoordinateSplit i).symm ⁻¹' (Set.univ.pi s) =
      s i ×ˢ Set.univ.pi (fun j : {j : I // j ≠ i} ↦ s j) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      exact ⟨by simpa only [gaussianCoordinateSplit_symm_self] using h i,
        fun j ↦ by simpa only [gaussianCoordinateSplit_symm_other] using h j⟩
    · intro h j
      by_cases hj : j = i
      · subst j
        simpa only [gaussianCoordinateSplit_symm_self] using h.1
      · exact (gaussianCoordinateSplit_symm_other i p ⟨j, hj⟩) ▸ h.2 ⟨j, hj⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (by simp)
    (fun j ↦ standardNormal (s j)), mul_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem integral_standardGaussianVector_split (i : I) (f : (I → ℝ) → ℝ)
    (hf : Integrable f (standardGaussianVector I)) :
    (∫ g, f g ∂standardGaussianVector I) =
      ∫ r, (∫ z, f ((gaussianCoordinateSplit i).symm (z, r)) ∂standardNormal)
        ∂standardGaussianVector {j : I // j ≠ i} := by
  have h := gaussianCoordinateSplit_preserving i
  have hi := h.integrable_comp_of_integrable hf
  exact (h.integral_comp' f).symm.trans (integral_prod_symm _ hi)

end CoordinateSplit

section PhysicalDerivative

variable {S I : Type} [Fintype S] [Fintype I]

def coordinateMonomialBase (sites : I → Finset S) (v : I → ℝ) (i : I)
    (r : {j : I // j ≠ i} → ℝ) (σ : Config S) : ℝ :=
  ∑ j : {j : I // j ≠ i}, Real.sqrt (v j) * r j * spinMonomial sites j σ

omit [Fintype S] in
theorem monomialExponent_update_split (sites : I → Finset S) (v : I → ℝ) (i : I)
    (u z : ℝ) (r : {j : I // j ≠ i} → ℝ) (σ : Config S) :
    monomialExponent sites (Function.update v i u) ((gaussianCoordinateSplit i).symm (z, r)) σ =
      coordinateMonomialBase sites v i r σ + (Real.sqrt u * z) * spinMonomial sites i σ := by
  let f (j : I) := Real.sqrt (Function.update v i u j) * (gaussianCoordinateSplit i).symm (z, r) j *
    spinMonomial sites j σ
  change (∑ j, f j) = _
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ i)]
  congr 1
  · rw [Finset.sum_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (by simp) f]
    unfold coordinateMonomialBase
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, Function.update_of_ne j.property, gaussianCoordinateSplit_symm_other]
  · simp only [f, Function.update_self, gaussianCoordinateSplit_symm_self]

private theorem monomialPartition_update_split (sites : I → Finset S) (v : I → ℝ) (i : I)
    (u z : ℝ) (r : {j : I // j ≠ i} → ℝ) :
    monomialPartition sites (Function.update v i u) ((gaussianCoordinateSplit i).symm (z, r)) =
      signedTiltPartition (coordinateMonomialBase sites v i r) (spinMonomial sites i) (Real.sqrt u * z) := by
  unfold monomialPartition signedTiltPartition
  simp only [monomialExponent_update_split]

private theorem meanSpinMonomial_eq_signedTilt (sites : I → Finset S) (v g : I → ℝ) (i : I)
    (base : Config S → ℝ) (x : ℝ)
    (hExp : ∀ σ, monomialExponent sites v g σ = base σ + x * spinMonomial sites i σ) :
    meanSpinMonomial sites v g i = signedTiltMean base (spinMonomial sites i) x := by
  have hpart : monomialPartition sites v g = signedTiltPartition base (spinMonomial sites i) x := by
    simp [monomialPartition, signedTiltPartition, hExp]
  unfold meanSpinMonomial monomialGibbsWeight signedTiltMean
  simp only [hExp, hpart, div_mul_eq_mul_div, Finset.sum_div]

theorem abs_meanSpinMonomial_le_one (sites : I → Finset S) (v g : I → ℝ) (i : I) :
    |meanSpinMonomial sites v g i| ≤ 1 := by
  rw [meanSpinMonomial_eq_signedTilt sites v g i (monomialExponent sites v g) 0 (by simp)]
  exact abs_signedTiltMean_le_one _ _ _ (spinMonomial_sq sites i)

private theorem continuous_meanSpinMonomial (sites : I → Finset S) (v : I → ℝ) (i : I) :
    Continuous (fun g ↦ meanSpinMonomial sites v g i) := by
  have hc : Continuous (monomialPartition sites v) := by
    unfold monomialPartition monomialExponent
    fun_prop
  have hWeight (σ : Config S) : Continuous (monomialGibbsWeight sites v · σ) := by
    unfold monomialGibbsWeight
    apply Continuous.div _ hc (fun g ↦ (monomialPartition_pos sites v g).ne')
    unfold monomialExponent
    fun_prop
  unfold meanSpinMonomial
  exact continuous_finsetSum _ fun σ _ ↦ (hWeight σ).mul continuous_const

private theorem integrable_meanSpinMonomialSquare (sites : I → Finset S) (v : I → ℝ) (i : I) :
    Integrable (fun g ↦ (meanSpinMonomial sites v g i) ^ 2) (standardGaussianVector I) := by
  have hMean := continuous_meanSpinMonomial sites v i
  apply Integrable.of_bound (hMean.pow 2).aestronglyMeasurable 1
  exact ae_of_all _ fun g ↦ by
    change ‖(meanSpinMonomial sites v g i) ^ 2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_meanSpinMonomial_le_one sites v g i) 2).trans_eq (by norm_num)

theorem integral_coord_mul_meanSpinMonomial (sites : I → Finset S) (v : I → ℝ) (i : I) :
    (∫ g, g i * meanSpinMonomial sites v g i ∂standardGaussianVector I) =
      Real.sqrt (v i) * (1 - ∫ g, (meanSpinMonomial sites v g i) ^ 2 ∂standardGaussianVector I) := by
  have hX : Integrable (fun z : ℝ ↦ z) standardNormal := by
    change Integrable id (gaussianReal 0 1)
    exact memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have hEval : MeasurePreserving (fun g : I → ℝ ↦ g i) (standardGaussianVector I) standardNormal :=
    measurePreserving_eval (μ := fun _ : I ↦ standardNormal) i
  have hL : Integrable (fun g => g i * meanSpinMonomial sites v g i) (standardGaussianVector I) :=
    (hEval.integrable_comp_of_integrable hX).mul_bdd
    (c := 1) (continuous_meanSpinMonomial sites v i).aestronglyMeasurable
    (ae_of_all _ fun g ↦ by simpa only [Real.norm_eq_abs] using abs_meanSpinMonomial_le_one sites v g i)
  have hSquare := integrable_meanSpinMonomialSquare sites v i
  have hR : Integrable (fun g => Real.sqrt (v i) * (1 - (meanSpinMonomial sites v g i) ^ 2))
      (standardGaussianVector I) := ((integrable_const (1 : ℝ)).sub hSquare).const_mul _
  calc
    _ = ∫ g, Real.sqrt (v i) * (1 - (meanSpinMonomial sites v g i) ^ 2)
          ∂standardGaussianVector I := by
      rw [integral_standardGaussianVector_split i _ hL, integral_standardGaussianVector_split i _ hR]
      apply integral_congr_ae
      apply ae_of_all
      intro r
      let base := coordinateMonomialBase sites v i r
      let f (z : ℝ) := signedTiltMean base (spinMonomial sites i) (Real.sqrt (v i) * z)
      have hf (z : ℝ) : meanSpinMonomial sites v ((gaussianCoordinateSplit i).symm (z, r)) i = f z := by
        apply meanSpinMonomial_eq_signedTilt
        intro σ
        simpa only [Function.update_eq_self] using
          monomialExponent_update_split sites v i (v i) z r σ
      have hd (z : ℝ) : HasDerivAt f (Real.sqrt (v i) * (1 - f z ^ 2)) z := by
        have h := (hasDerivAt_signedTiltMean base (spinMonomial sites i) (Real.sqrt (v i) * z)
          (spinMonomial_sq sites i)).comp z ((hasDerivAt_id z).const_mul (Real.sqrt (v i)))
        rw [mul_one] at h
        change HasDerivAt f ((1 - f z ^ 2) * Real.sqrt (v i)) z at h
        simpa only [mul_comm] using h
      have hdif : Differentiable ℝ f := fun z => (hd z).differentiableAt
      have hBound (z : ℝ) : ‖f z‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        exact abs_signedTiltMean_le_one _ _ _ (spinMonomial_sq sites i)
      have hfInt : Integrable f standardNormal :=
        Integrable.of_bound hdif.continuous.aestronglyMeasurable 1 (ae_of_all _ hBound)
      have hxf := hX.mul_bdd hdif.continuous.aestronglyMeasurable (ae_of_all _ hBound)
      have hfSq : Integrable (fun z => f z ^ 2) standardNormal := by
        simpa only [pow_two] using
          hfInt.mul_bdd hdif.continuous.aestronglyMeasurable (ae_of_all _ hBound)
      have heq : deriv f = fun z => Real.sqrt (v i) * (1 - f z ^ 2) := funext fun z => (hd z).deriv
      have hdf : Integrable (deriv f) standardNormal := by
        rw [heq]
        exact ((integrable_const (1 : ℝ)).sub hfSq).const_mul _
      simp_rw [gaussianCoordinateSplit_symm_self, hf]
      simpa only [heq] using standardNormal_integral_mul_eq_integral_deriv hdif hfInt hxf hdf
    _ = _ := by
      rw [integral_const_mul, integral_sub (integrable_const _) hSquare]
      simp

theorem monomialPressure_hasDerivWithinAt_coordinate (sites : I → Finset S)
    (v : I → ℝ) (i : I) (hi : 0 ≤ v i) :
    HasDerivWithinAt (fun u ↦ monomialPressure sites (Function.update v i u))
      (monomialVarianceSlope sites v i) (Ici 0) (v i) := by
  let R := {j : I // j ≠ i}
  let F (u : ℝ) (r : R → ℝ) := scalarGaussianHeat (fun x ↦
    Real.log (signedTiltPartition (coordinateMonomialBase sites v i r) (spinMonomial sites i) x)) u 0
  let M (u : ℝ) (r : R → ℝ) := scalarGaussianHeat (fun x ↦
    (signedTiltMean (coordinateMonomialBase sites v i r) (spinMonomial sites i) x) ^ 2) u 0
  let D (u : ℝ) (r : R → ℝ) := (1 - M u r) / 2
  have hHi (u : ℝ) (r : R → ℝ) :
      F u r = ∫ z, Real.log (monomialPartition sites (Function.update v i u)
        ((gaussianCoordinateSplit i).symm (z, r))) ∂standardNormal := by
    simp only [F, scalarGaussianHeat, zero_add, monomialPartition_update_split]
  have hMi (u : ℝ) (r : R → ℝ) :
      M u r = ∫ z, (meanSpinMonomial sites (Function.update v i u)
        ((gaussianCoordinateSplit i).symm (z, r)) i) ^ 2 ∂standardNormal := by
    unfold M scalarGaussianHeat
    simp only [zero_add]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by
      change (signedTiltMean (coordinateMonomialBase sites v i r) (spinMonomial sites i)
        (Real.sqrt u * z)) ^ 2 = (meanSpinMonomial sites (Function.update v i u)
          ((gaussianCoordinateSplit i).symm (z, r)) i) ^ 2
      rw [meanSpinMonomial_eq_signedTilt _ _ _ _ _ _
        (monomialExponent_update_split sites v i u z r)]
  have hF_integrable (u : ℝ) : Integrable (F u) (standardGaussianVector R) := by
    have hInt := (gaussianCoordinateSplit_preserving i).integrable_comp_of_integrable
      (integrable_monomialLogPartition sites (Function.update v i u))
    rw [funext (hHi u)]
    simpa only [Function.comp_def] using hInt.integral_prod_right
  have hM_integrable (u : ℝ) : Integrable (M u) (standardGaussianVector R) := by
    have hInt := (gaussianCoordinateSplit_preserving i).integrable_comp_of_integrable
      (integrable_meanSpinMonomialSquare sites (Function.update v i u) i)
    rw [funext (hMi u)]
    simpa only [Function.comp_def] using hInt.integral_prod_right
  have hDr (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) (r : R → ℝ) :
      HasDerivWithinAt (fun w ↦ F w r) (D u r) (Ici 0) u :=
    hasDerivWithinAt_signedTiltGaussianVariance _ _ (spinMonomial_sq sites i) hu
  have hD_bound (u : ℝ) (_ : u ∈ Ici (0 : ℝ)) (r : R → ℝ) : ‖D u r‖ ≤ 1 / 2 := by
    let m (z : ℝ) := signedTiltMean (coordinateMonomialBase sites v i r) (spinMonomial sites i)
      (Real.sqrt u * z)
    have hmcont : Continuous m := continuous_iff_continuousAt.2 fun z ↦ by
      have hm := (hasDerivAt_signedTiltMean (coordinateMonomialBase sites v i r)
        (spinMonomial sites i) (Real.sqrt u * z) (spinMonomial_sq sites i)).continuousAt
      exact hm.comp (by fun_prop)
    have hm (z : ℝ) : m z ^ 2 ≤ 1 := by
      have h := abs_signedTiltMean_le_one (coordinateMonomialBase sites v i r) (spinMonomial sites i)
        (Real.sqrt u * z) (spinMonomial_sq sites i)
      calc
        _ = |m z| ^ 2 := (sq_abs _).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = _ := by norm_num
    have hMint : Integrable (fun z ↦ m z ^ 2) standardNormal := by
      apply Integrable.of_bound (hmcont.pow 2).aestronglyMeasurable 1
      exact ae_of_all _ fun z ↦ by
        change ‖m z ^ 2‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (m z))]
        exact hm z
    have hnonneg : 0 ≤ M u r := by
      simp only [M, scalarGaussianHeat, zero_add]
      exact integral_nonneg (fun _ ↦ sq_nonneg _)
    have hle : M u r ≤ 1 := by
      unfold M scalarGaussianHeat
      simp only [zero_add]
      simpa only [m, integral_const, probReal_univ, smul_eq_mul, one_mul] using
        integral_mono hMint (integrable_const (1 : ℝ)) hm
    change ‖(1 - M u r) / 2‖ ≤ 1 / 2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hle) (by norm_num))]
    linarith
  have hPressure : (fun u ↦ monomialPressure sites (Function.update v i u)) =
      fun u ↦ ∫ r, F u r ∂standardGaussianVector R := by
    funext u
    unfold monomialPressure
    simpa only [hHi] using integral_standardGaussianVector_split i _
      (integrable_monomialLogPartition sites (Function.update v i u))
  have hSlope : monomialVarianceSlope sites v i = ∫ r, D (v i) r ∂standardGaussianVector R := by
    have hm := integral_standardGaussianVector_split i _
      (integrable_meanSpinMonomialSquare sites (Function.update v i (v i)) i)
    have hmSplit : (∫ g, (meanSpinMonomial sites (Function.update v i (v i)) g i) ^ 2
        ∂standardGaussianVector I) = ∫ r, M (v i) r ∂standardGaussianVector R := by
      apply hm.trans
      exact integral_congr_ae (ae_of_all _ fun r ↦ (hMi (v i) r).symm)
    simp only [Function.update_eq_self] at hmSplit
    unfold monomialVarianceSlope D
    rw [integral_div, integral_sub (integrable_const _) (hM_integrable (v i)), integral_const,
      probReal_univ, smul_eq_mul, one_mul, hmSplit]
  rw [hPressure, hSlope]
  exact hasDerivWithinAt_integral_of_boundedDerivatives (convex_Ici 0) hi
    (fun u _ ↦ hF_integrable u) hDr hD_bound

end PhysicalDerivative

end

end SpinGlass
