-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.AffineVarianceCalculus
public import Parisi.Vendor.BL.SpinGlassOrder.DirectionalVariance
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set SpinGlass.Internal
open scoped BigOperators Classical ENNReal Topology

namespace SpinGlass

noncomputable section

variable {S I : Type} [Fintype S] [Fintype I]

def affineAmplitudeSlope (v d : I → ℝ) (s : ℝ) (i : I) : ℝ :=
  d i / (2 * Real.sqrt (affineVariances v d s i))

def affineAmplitudeCurvature (v d : I → ℝ) (s : ℝ) (i : I) : ℝ :=
  -(affineAmplitudeSlope v d s i) ^ 2 / Real.sqrt (affineVariances v d s i)

omit [Fintype I] in
private theorem hasDerivAt_affineAmplitude (v d : I → ℝ) (x : ℝ) (i : I)
    (hx : 0 < affineVariances v d x i) :
    HasDerivAt (fun y ↦ Real.sqrt (affineVariances v d y i)) (affineAmplitudeSlope v d x i) x := by
  have h := (Real.hasDerivAt_sqrt hx.ne').comp x
    ((hasDerivAt_const x (v i)).add ((hasDerivAt_id x).mul_const (d i)))
  simpa [affineAmplitudeSlope, affineVariances, Function.comp_def, div_eq_mul_inv, mul_comm] using h

omit [Fintype I] in
private theorem hasDerivAt_affineAmplitudeSlope (v d : I → ℝ) (x : ℝ) (i : I)
    (hx : 0 < affineVariances v d x i) :
    HasDerivAt (fun y ↦ affineAmplitudeSlope v d y i) (affineAmplitudeCurvature v d x i) x := by
  have hs := hasDerivAt_affineAmplitude v d x i hx
  have hsq := (Real.sqrt_pos.2 hx).ne'
  have h := (hasDerivAt_const x (d i)).div (hs.const_mul 2) (mul_ne_zero (by norm_num) hsq)
  convert h using 1
  · rfl
  · unfold affineAmplitudeCurvature affineAmplitudeSlope
    field_simp
    ring

def monomialGibbsAverage (sites : I → Finset S) (v g : I → ℝ) (f : Config S → ℝ) : ℝ :=
  ∑ σ : Config S, monomialGibbsWeight sites v g σ * f σ

private theorem monomialGibbsAverage_eq_div (sites : I → Finset S) (v g : I → ℝ)
    (f : Config S → ℝ) :
    monomialGibbsAverage sites v g f =
      (∑ σ : Config S, Real.exp (monomialExponent sites v g σ) * f σ) /
        monomialPartition sites v g := by
  unfold monomialGibbsAverage monomialGibbsWeight
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  ring

private theorem monomialGibbsAverage_add (sites : I → Finset S) (v g : I → ℝ)
    (f h : Config S → ℝ) :
    monomialGibbsAverage sites v g (fun σ ↦ f σ + h σ) =
      monomialGibbsAverage sites v g f + monomialGibbsAverage sites v g h := by
  simp only [monomialGibbsAverage, mul_add, Finset.sum_add_distrib]

def monomialDirectionalScore (sites : I → Finset S) (w g : I → ℝ) (σ : Config S) : ℝ :=
  ∑ i, w i * g i * spinMonomial sites i σ

omit [Fintype S] in
private theorem hasDerivAt_monomialDirectionalScore (sites : I → Finset S)
    (w : ℝ → I → ℝ) (w' g : I → ℝ) (x : ℝ) (σ : Config S)
    (hw : ∀ i, HasDerivAt (fun y ↦ w y i) (w' i) x) :
    HasDerivAt (fun y ↦ monomialDirectionalScore sites (w y) g σ)
      (monomialDirectionalScore sites w' g σ) x := by
  unfold monomialDirectionalScore
  exact HasDerivAt.fun_sum fun i _ ↦ ((hw i).mul_const (g i)).mul_const (spinMonomial sites i σ)

omit [Fintype S] in
private theorem hasDerivAt_monomialExponent_affine (sites : I → Finset S) (v d g : I → ℝ)
    (x : ℝ) (σ : Config S) (hx : ∀ i, 0 < affineVariances v d x i) :
    HasDerivAt (fun y ↦ monomialExponent sites (affineVariances v d y) g σ)
      (monomialDirectionalScore sites (affineAmplitudeSlope v d x) g σ) x :=
  hasDerivAt_monomialDirectionalScore sites (fun y i ↦ Real.sqrt (affineVariances v d y i))
    (affineAmplitudeSlope v d x) g x σ fun i ↦ hasDerivAt_affineAmplitude v d x i (hx i)

omit [Fintype S] in
private theorem hasDerivAt_monomialDirectionalScore_affine (sites : I → Finset S)
    (v d g : I → ℝ) (x : ℝ) (σ : Config S) (hx : ∀ i, 0 < affineVariances v d x i) :
    HasDerivAt (fun y ↦ monomialDirectionalScore sites (affineAmplitudeSlope v d y) g σ)
      (monomialDirectionalScore sites (affineAmplitudeCurvature v d x) g σ) x :=
  hasDerivAt_monomialDirectionalScore sites (affineAmplitudeSlope v d)
    (affineAmplitudeCurvature v d x) g x σ fun i ↦ hasDerivAt_affineAmplitudeSlope v d x i (hx i)

def affineGibbsScore (sites : I → Finset S) (v d : I → ℝ) (s : ℝ) (g : I → ℝ) : ℝ :=
  monomialGibbsAverage sites (affineVariances v d s) g
    (monomialDirectionalScore sites (affineAmplitudeSlope v d s) g)

def affineGibbsScoreVariance (sites : I → Finset S) (v d : I → ℝ) (s : ℝ) (g : I → ℝ) : ℝ :=
  monomialGibbsAverage sites (affineVariances v d s) g
      (fun σ ↦ monomialDirectionalScore sites (affineAmplitudeSlope v d s) g σ ^ 2) -
    affineGibbsScore sites v d s g ^ 2

def affineGibbsCurvature (sites : I → Finset S) (v d : I → ℝ) (s : ℝ) (g : I → ℝ) : ℝ :=
  monomialGibbsAverage sites (affineVariances v d s) g
    (monomialDirectionalScore sites (affineAmplitudeCurvature v d s) g)

theorem hasDerivAt_affineGibbsScore (sites : I → Finset S) (v d g : I → ℝ)
    (x : ℝ) (hx : ∀ i, 0 < affineVariances v d x i) :
    HasDerivAt (fun y ↦ affineGibbsScore sites v d y g)
      (affineGibbsScoreVariance sites v d x g + affineGibbsCurvature sites v d x g) x := by
  let a := affineVariances v d
  let X (y : ℝ) (σ : Config S) := monomialDirectionalScore sites (affineAmplitudeSlope v d y) g σ
  let Y := monomialDirectionalScore sites (affineAmplitudeCurvature v d x) g
  let E (y : ℝ) (σ : Config S) := Real.exp (monomialExponent sites (a y) g σ)
  have hE (σ : Config S) : HasDerivAt (fun y ↦ E y σ) (E x σ * X x σ) x :=
    (hasDerivAt_monomialExponent_affine sites v d g x σ hx).exp
  have hZ : HasDerivAt (fun y ↦ monomialPartition sites (a y) g)
      (∑ σ, E x σ * X x σ) x :=
    HasDerivAt.fun_sum fun σ _ ↦ hE σ
  have hN : HasDerivAt (fun y ↦ ∑ σ, E y σ * X y σ)
      (∑ σ, E x σ * (X x σ ^ 2 + Y σ)) x := by
    apply HasDerivAt.fun_sum
    intro σ _
    convert (hE σ).mul (hasDerivAt_monomialDirectionalScore_affine sites v d g x σ hx) using 1
    ring
  have h := hN.div hZ (monomialPartition_pos sites (a x) g).ne'
  have hFn (y : ℝ) : (∑ σ, E y σ * X y σ) / monomialPartition sites (a y) g =
      affineGibbsScore sites v d y g :=
    (monomialGibbsAverage_eq_div sites (a y) g (X y)).symm
  convert h using 1
  · funext y
    exact (hFn y).symm
  · unfold affineGibbsScoreVariance affineGibbsCurvature
    change monomialGibbsAverage sites (a x) g (fun σ ↦ X x σ ^ 2) -
      monomialGibbsAverage sites (a x) g (X x) ^ 2 +
        monomialGibbsAverage sites (a x) g Y = _
    rw [sub_add_eq_add_sub, ← monomialGibbsAverage_add]
    simp only [monomialGibbsAverage_eq_div]
    change (∑ σ, E x σ * (X x σ ^ 2 + Y σ)) / monomialPartition sites (a x) g -
      ((∑ σ, E x σ * X x σ) / monomialPartition sites (a x) g) ^ 2 = _
    field_simp [(monomialPartition_pos sites (a x) g).ne']

omit [Fintype I] in
private theorem continuous_affineVariance (v d : I → ℝ) (i : I) :
    Continuous (fun y ↦ affineVariances v d y i) :=
  continuous_const.add (continuous_id.mul continuous_const)

private theorem isOpen_positiveAffineVariances (v d : I → ℝ) :
    IsOpen {y | ∀ i, 0 < affineVariances v d y i} := by
  have heq : {y | ∀ i, 0 < affineVariances v d y i} =
      ⋂ i, (fun y ↦ affineVariances v d y i) ⁻¹' Ioi 0 := by
    ext y
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (continuous_affineVariance v d i).isOpen_preimage _ isOpen_Ioi

private theorem affineAmplitudes_locally_bounded (v d : I → ℝ) (x : ℝ)
    (hx : ∀ i, 0 < affineVariances v d x i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ i,
      |affineAmplitudeSlope v d y i| ≤ C ∧ |affineAmplitudeCurvature v d y i| ≤ C := by
  let C := 1 + ∑ i, (|affineAmplitudeSlope v d x i| + |affineAmplitudeCurvature v d x i|)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, eventually_all.2 fun i ↦ ?_⟩
  have hsingle := Finset.single_le_sum
    (s := (Finset.univ : Finset I)) (f := fun i ↦
      |affineAmplitudeSlope v d x i| + |affineAmplitudeCurvature v d x i|)
    (fun j _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  have hSlope : ContinuousAt (fun y ↦ affineAmplitudeSlope v d y i) x :=
    (hasDerivAt_affineAmplitudeSlope v d x i (hx i)).continuousAt
  have hSqrt : ContinuousAt (fun y ↦ Real.sqrt (affineVariances v d y i)) x :=
    (hasDerivAt_affineAmplitude v d x i (hx i)).continuousAt
  have hCurv : ContinuousAt (fun y ↦ affineAmplitudeCurvature v d y i) x :=
    (hSlope.pow 2).neg.div hSqrt (Real.sqrt_pos.2 (hx i)).ne'
  have hSlopeBound : |affineAmplitudeSlope v d x i| < C := by
    dsimp [C]
    linarith [abs_nonneg (affineAmplitudeCurvature v d x i)]
  have hCurvBound : |affineAmplitudeCurvature v d x i| < C := by
    dsimp [C]
    linarith [abs_nonneg (affineAmplitudeSlope v d x i)]
  exact ((hSlope.abs.eventually_lt continuousAt_const hSlopeBound).and
    (hCurv.abs.eventually_lt continuousAt_const hCurvBound)).mono fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩

private def gaussianAbsMass (g : I → ℝ) : ℝ :=
  ∑ i, |g i|

local instance standardNormal_probability : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

local instance standardGaussianVector_probability : IsProbabilityMeasure (standardGaussianVector I) := by
  unfold standardGaussianVector
  infer_instance

private theorem memLp_two_gaussianAbsMass :
    MemLp (gaussianAbsMass (I := I)) 2 (standardGaussianVector I) := by
  apply memLp_finsetSum
  intro i _
  have hEval : MeasurePreserving (fun g : I → ℝ ↦ g i) (standardGaussianVector I) standardNormal :=
    measurePreserving_eval (μ := fun _ : I ↦ standardNormal) i
  have h : MemLp (fun z : ℝ ↦ z) 2 standardNormal := by
    change MemLp id 2 (gaussianReal 0 1)
    exact memLp_id_gaussianReal 2
  simpa only [Real.norm_eq_abs, Function.comp_apply] using (h.comp_measurePreserving hEval).norm

omit [Fintype S] in
private theorem abs_monomialDirectionalScore_le (sites : I → Finset S)
    (w g : I → ℝ) (σ : Config S) {C : ℝ} (hC : ∀ i, |w i| ≤ C) :
    |monomialDirectionalScore sites w g σ| ≤ C * gaussianAbsMass g := by
  unfold monomialDirectionalScore gaussianAbsMass
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_spinMonomial, mul_one]
  exact mul_le_mul_of_nonneg_right (hC i) (abs_nonneg _)

private theorem abs_monomialGibbsAverage_le (sites : I → Finset S) (a g : I → ℝ)
    (f : Config S → ℝ) {C : ℝ} (hC : ∀ σ, |f σ| ≤ C) :
    |monomialGibbsAverage sites a g f| ≤ C := by
  unfold monomialGibbsAverage
  have hpos (σ : Config S) : 0 ≤ monomialGibbsWeight sites a g σ :=
    (monomialGibbsWeight_mem_Icc sites a g σ).1
  calc
    _ ≤ ∑ σ, |monomialGibbsWeight sites a g σ * f σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, monomialGibbsWeight sites a g σ * C := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, abs_of_nonneg (hpos σ)]
      exact mul_le_mul_of_nonneg_left (hC σ) (hpos σ)
    _ = C := by rw [← Finset.sum_mul, sum_monomialGibbsWeight, one_mul]

omit [Fintype S] in
private theorem continuous_monomialDirectionalScore (sites : I → Finset S) (w : I → ℝ)
    (σ : Config S) : Continuous (fun g ↦ monomialDirectionalScore sites w g σ) := by
  unfold monomialDirectionalScore
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun g : I → ℝ ↦ g i) := continuous_apply i
  exact (continuous_const.mul h).mul continuous_const

private theorem continuous_monomialGibbsAverage (sites : I → Finset S) (a : I → ℝ)
    (f : (I → ℝ) → Config S → ℝ) (hf : ∀ σ, Continuous (fun g ↦ f g σ)) :
    Continuous (fun g ↦ monomialGibbsAverage sites a g (f g)) := by
  unfold monomialGibbsAverage
  exact continuous_finsetSum _ fun σ _ ↦ (continuous_monomialGibbsWeight sites a σ).mul (hf σ)

private theorem continuous_affineGibbsScore (sites : I → Finset S) (v d : I → ℝ) (x : ℝ) :
    Continuous (affineGibbsScore sites v d x) :=
  continuous_monomialGibbsAverage sites _ _ (continuous_monomialDirectionalScore sites _)

private theorem continuous_affineGibbsScoreVariance (sites : I → Finset S) (v d : I → ℝ) (x : ℝ) :
    Continuous (affineGibbsScoreVariance sites v d x) :=
  (continuous_monomialGibbsAverage sites _ _ fun σ ↦
    (continuous_monomialDirectionalScore sites _ σ).pow 2).sub
    ((continuous_affineGibbsScore sites v d x).pow 2)

private theorem continuous_affineGibbsCurvature (sites : I → Finset S) (v d : I → ℝ) (x : ℝ) :
    Continuous (affineGibbsCurvature sites v d x) :=
  continuous_monomialGibbsAverage sites _ _ (continuous_monomialDirectionalScore sites _)

private theorem abs_affineGibbsScore_le (sites : I → Finset S) (v d : I → ℝ) (x : ℝ)
    (g : I → ℝ) {C : ℝ} (hC : ∀ i, |affineAmplitudeSlope v d x i| ≤ C) :
    |affineGibbsScore sites v d x g| ≤ C * gaussianAbsMass g :=
  abs_monomialGibbsAverage_le sites _ _ _ fun σ ↦
    abs_monomialDirectionalScore_le sites _ _ σ hC

private theorem abs_affineGibbsCurvature_le (sites : I → Finset S) (v d : I → ℝ) (x : ℝ)
    (g : I → ℝ) {C : ℝ} (hC : ∀ i, |affineAmplitudeCurvature v d x i| ≤ C) :
    |affineGibbsCurvature sites v d x g| ≤ C * gaussianAbsMass g :=
  abs_monomialGibbsAverage_le sites _ _ _ fun σ ↦
    abs_monomialDirectionalScore_le sites _ _ σ hC

private theorem abs_affineGibbsScoreVariance_le (sites : I → Finset S) (v d : I → ℝ) (x : ℝ)
    (g : I → ℝ) {C : ℝ} (hC : ∀ i, |affineAmplitudeSlope v d x i| ≤ C) :
    |affineGibbsScoreVariance sites v d x g| ≤ 2 * (C * gaussianAbsMass g) ^ 2 := by
  have h₁ := abs_monomialGibbsAverage_le sites (affineVariances v d x) g
    (fun σ ↦ monomialDirectionalScore sites (affineAmplitudeSlope v d x) g σ ^ 2)
    (C := (C * gaussianAbsMass g) ^ 2) fun σ ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_monomialDirectionalScore_le sites _ _ σ hC) 2
  have h₂ : |affineGibbsScore sites v d x g ^ 2| ≤ (C * gaussianAbsMass g) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_affineGibbsScore_le sites v d x g hC) 2
  unfold affineGibbsScoreVariance
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem hasDerivAt_integral_affineGibbsScore (sites : I → Finset S) (v d : I → ℝ)
    (x : ℝ) (hx : ∀ i, 0 < affineVariances v d x i) :
    HasDerivAt (fun y ↦ ∫ g, affineGibbsScore sites v d y g ∂standardGaussianVector I)
      ((∫ g, affineGibbsScoreVariance sites v d x g ∂standardGaussianVector I) +
        (∫ g, affineGibbsCurvature sites v d x g ∂standardGaussianVector I)) x := by
  let μ := standardGaussianVector I
  obtain ⟨C, _, hB⟩ := affineAmplitudes_locally_bounded v d x hx
  let M (g : I → ℝ) := C * gaussianAbsMass g
  let U (g : I → ℝ) := 2 * (M g) ^ 2
  have hMem : MemLp M 2 μ := memLp_two_gaussianAbsMass.const_mul C
  have hM : Integrable M μ := hMem.integrable (by norm_num)
  have hU : Integrable U μ := by
    have h := hMem.integrable_norm_pow (p := 2) (by norm_num)
    have hs : Integrable (fun g ↦ (M g) ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using h
    exact hs.const_mul 2
  have hxB := hB.self_of_nhds
  have hFint : Integrable (affineGibbsScore sites v d x) μ :=
    hM.mono' (continuous_affineGibbsScore sites v d x).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs]
        exact abs_affineGibbsScore_le sites v d x g fun i ↦ (hxB i).1)
  have hVint : Integrable (affineGibbsScoreVariance sites v d x) μ :=
    hU.mono' (continuous_affineGibbsScoreVariance sites v d x).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs]
        exact abs_affineGibbsScoreVariance_le sites v d x g fun i ↦ (hxB i).1)
  have hCint : Integrable (affineGibbsCurvature sites v d x) μ :=
    hM.mono' (continuous_affineGibbsCurvature sites v d x).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs]
        exact abs_affineGibbsCurvature_le sites v d x g fun i ↦ (hxB i).2)
  let s := {y : ℝ | (∀ i, 0 < affineVariances v d y i) ∧
    ∀ i, |affineAmplitudeSlope v d y i| ≤ C ∧ |affineAmplitudeCurvature v d y i| ≤ C}
  have hPos : ∀ᶠ y in 𝓝 x, ∀ i, 0 < affineVariances v d y i :=
    (isOpen_positiveAffineVariances v d).mem_nhds hx
  have hs : s ∈ 𝓝 x := hPos.and hB
  have hD (y : ℝ) (g : I → ℝ) (hy : y ∈ s) :
      ‖affineGibbsScoreVariance sites v d y g + affineGibbsCurvature sites v d y g‖ ≤ U g + M g := by
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_affineGibbsScoreVariance_le sites v d y g fun i ↦ (hy.2 i).1)
      (abs_affineGibbsCurvature_le sites v d y g fun i ↦ (hy.2 i).2))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) hs
    (Eventually.of_forall fun y ↦ (continuous_affineGibbsScore sites v d y).aestronglyMeasurable)
    hFint (hVint.add hCint).aestronglyMeasurable
    (ae_of_all _ fun g y hy ↦ hD y g hy) (hU.add hM)
    (ae_of_all _ fun g y hy ↦ hasDerivAt_affineGibbsScore sites v d g y hy.1)).2
  simpa only [integral_add hVint hCint] using h

private theorem monomialGibbsAverage_directionalScore_eq_sum
    (sites : I → Finset S) (a w g : I → ℝ) :
    monomialGibbsAverage sites a g (monomialDirectionalScore sites w g) =
      ∑ i, (w i * g i) * meanSpinMonomial sites a g i := by
  unfold monomialGibbsAverage monomialDirectionalScore meanSpinMonomial
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro σ _
  ring

private theorem integrable_coord_mul_meanSpinMonomial
    (sites : I → Finset S) (a : I → ℝ) (i : I) :
    Integrable (fun g ↦ g i * meanSpinMonomial sites a g i) (standardGaussianVector I) := by
  have hEval : MeasurePreserving (fun g : I → ℝ ↦ g i) (standardGaussianVector I) standardNormal :=
    measurePreserving_eval (μ := fun _ : I ↦ standardNormal) i
  have h : Integrable (fun z : ℝ ↦ z) standardNormal := by
    change Integrable id (gaussianReal 0 1)
    exact memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have hMean : Continuous (fun g ↦ meanSpinMonomial sites a g i) :=
    continuous_monomialGibbsAverage sites a _ fun σ ↦
      (continuous_const : Continuous (fun _ : I → ℝ ↦ spinMonomial sites i σ))
  exact (hEval.integrable_comp_of_integrable h).mul_bdd (c := 1) hMean.aestronglyMeasurable
    (ae_of_all _ fun g ↦ by simpa only [Real.norm_eq_abs] using abs_meanSpinMonomial_le_one sites a g i)

private theorem integral_monomialGibbsAverage_directionalScore
    (sites : I → Finset S) (a w : I → ℝ) :
    (∫ g, monomialGibbsAverage sites a g (monomialDirectionalScore sites w g)
      ∂standardGaussianVector I) =
    ∑ i, w i * (Real.sqrt (a i) * (1 - ∫ g, (meanSpinMonomial sites a g i) ^ 2
      ∂standardGaussianVector I)) := by
  simp_rw [monomialGibbsAverage_directionalScore_eq_sum, mul_assoc]
  have hSummand (i : I) :
      Integrable (fun g ↦ w i * (g i * meanSpinMonomial sites a g i)) (standardGaussianVector I) :=
    (integrable_coord_mul_meanSpinMonomial sites a i).const_mul (w i)
  rw [integral_finsetSum _ (fun i _ ↦ hSummand i)]
  simp_rw [integral_const_mul, integral_coord_mul_meanSpinMonomial]

private theorem integral_affineGibbsScore_eq_slope (sites : I → Finset S) (v d : I → ℝ)
    (x : ℝ) (hx : ∀ i, 0 < affineVariances v d x i) :
    (∫ g, affineGibbsScore sites v d x g ∂standardGaussianVector I) =
      ∑ i, d i * monomialVarianceSlope sites (affineVariances v d x) i := by
  simp only [affineGibbsScore]
  rw [integral_monomialGibbsAverage_directionalScore]
  apply Finset.sum_congr rfl
  intro i _
  unfold affineAmplitudeSlope monomialVarianceSlope
  field_simp [(Real.sqrt_pos.2 (hx i)).ne']

def affineGibbsHeatCorrection (sites : I → Finset S) (v d : I → ℝ) (x : ℝ) : ℝ :=
  ∑ i, (affineAmplitudeSlope v d x i) ^ 2 * (1 -
    ∫ g, (meanSpinMonomial sites (affineVariances v d x) g i) ^ 2 ∂standardGaussianVector I)

private theorem integral_affineGibbsCurvature_eq_neg_correction (sites : I → Finset S)
    (v d : I → ℝ) (x : ℝ) (hx : ∀ i, 0 < affineVariances v d x i) :
    (∫ g, affineGibbsCurvature sites v d x g ∂standardGaussianVector I) =
      -affineGibbsHeatCorrection sites v d x := by
  simp only [affineGibbsCurvature]
  rw [integral_monomialGibbsAverage_directionalScore, affineGibbsHeatCorrection,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold affineAmplitudeCurvature
  field_simp [(Real.sqrt_pos.2 (hx i)).ne']

theorem monomialPressure_affine_hasDerivAt (sites : I → Finset S)
    (v d : I → ℝ) (x : ℝ) (hx : ∀ i, 0 < affineVariances v d x i) :
    HasDerivAt (fun y ↦ monomialPressure sites (affineVariances v d y))
      (∑ i, d i * monomialVarianceSlope sites (affineVariances v d x) i) x :=
  (monomialPressure_hasDerivWithinAt_affine sites v d
    (s := {y | ∀ i, 0 < affineVariances v d y i}) hx
    (fun _ hy i ↦ (hy i).le)).hasDerivAt ((isOpen_positiveAffineVariances v d).mem_nhds hx)

theorem monomialPressure_affine_hasDerivAt_second (sites : I → Finset S)
    (v d : I → ℝ) (x : ℝ) (hx : ∀ i, 0 < affineVariances v d x i) :
    HasDerivAt (fun y ↦ ∑ i, d i * monomialVarianceSlope sites (affineVariances v d y) i)
      ((∫ g, affineGibbsScoreVariance sites v d x g ∂standardGaussianVector I) -
        affineGibbsHeatCorrection sites v d x) x := by
  have h := hasDerivAt_integral_affineGibbsScore sites v d x hx
  rw [integral_affineGibbsCurvature_eq_neg_correction sites v d x hx, ← sub_eq_add_neg] at h
  apply h.congr_of_eventuallyEq
  have hPos : ∀ᶠ y in 𝓝 x, ∀ i, 0 < affineVariances v d y i :=
    (isOpen_positiveAffineVariances v d).mem_nhds hx
  exact hPos.mono fun y hy ↦ (integral_affineGibbsScore_eq_slope sites v d y hy).symm

theorem affineGibbsSecondDerivative_nonpos {n : ℕ} (sites : Fin n → Finset S)
    (v d : Fin n → ℝ) (x : ℝ) :
    (∫ g, affineGibbsScoreVariance sites v d x g ∂standardGaussianVector (Fin n)) -
      affineGibbsHeatCorrection sites v d x ≤ 0 := by
  apply sub_nonpos.mpr
  exact expectedGibbsDirectionalVariance_le sites (affineVariances v d x)
    (affineAmplitudeSlope v d x)

theorem monomialPressure_concaveOn_affine_positive_fin {n : ℕ} (sites : Fin n → Finset S)
    (v d : Fin n → ℝ) {s : Set ℝ} (hs : Convex ℝ s)
    (hPos : ∀ x ∈ s, ∀ i, 0 < affineVariances v d x i) :
    ConcaveOn ℝ s (fun x ↦ monomialPressure sites (affineVariances v d x)) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos hs
    (fun x hx ↦ (monomialPressure_affine_hasDerivAt sites v d x (hPos x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (monomialPressure_affine_hasDerivAt sites v d x (hPos x (interior_subset hx))).hasDerivWithinAt)
    (fun x hx ↦ (monomialPressure_affine_hasDerivAt_second sites v d x
      (hPos x (interior_subset hx))).hasDerivWithinAt) ?_
  exact fun x _ ↦ affineGibbsSecondDerivative_nonpos sites v d x

theorem monomialPressure_concaveOn_positive_fin {n : ℕ} (sites : Fin n → Finset S) :
    ConcaveOn ℝ {v : Fin n → ℝ | ∀ i, 0 < v i} (monomialPressure sites) := by
  have hD : Convex ℝ {v : Fin n → ℝ | ∀ i, 0 < v i} := by
    intro x hx y hy a b ha hb hab i
    change 0 < a * x i + b * y i
    rcases ha.eq_or_lt with ha' | ha'
    · have hb' : b = 1 := by linarith
      simpa [← ha', hb'] using hy i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  have hPath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∀ i, 0 < affineVariances x (y - x) t i := by
    have h := hD hx hy (a := 1 - t) (b := t) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have heq : affineVariances x (y - x) t = (1 - t) • x + t • y := by
      ext i
      change x i + t * (y i - x i) = (1 - t) * x i + t * y i
      ring
    rw [heq]
    exact h
  have h := (monomialPressure_concaveOn_affine_positive_fin sites x (y - x)
    (convex_Icc (0 : ℝ) 1) hPath).2 (x := 0) (y := 1) (by norm_num) (by norm_num) ha hb hab
  have h0 : affineVariances x (y - x) 0 = x := by
    ext i
    simp [affineVariances]
  have h1 : affineVariances x (y - x) 1 = y := by
    ext i
    simp [affineVariances]
  have hmix : affineVariances x (y - x) (a • (0 : ℝ) + b • (1 : ℝ)) = a • x + b • y := by
    ext i
    change x i + (a * 0 + b * 1) * (y i - x i) = a * x i + b * y i
    linear_combination - x i * hab
  simpa only [h0, h1, hmix] using h

end

end SpinGlass
