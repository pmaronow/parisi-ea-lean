-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC006

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable section

section Gibbs

variable {V : Type} [Fintype V]

def gibbsWeight (ω : SpinGlass.Disorder V) (σ : SpinGlass.Config V) : ℝ :=
  Real.exp (SpinGlass.finiteExponent ω σ) / SpinGlass.finitePartition ω

theorem finiteGibbsMean_eq_sum (ω : SpinGlass.Disorder V) (g : SpinGlass.Config V → ℝ) :
    SpinGlass.finiteGibbsMean ω g = ∑ σ, gibbsWeight ω σ * g σ := by
  unfold SpinGlass.finiteGibbsMean gibbsWeight
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem gibbsWeight_nonneg (ω : SpinGlass.Disorder V) (σ : SpinGlass.Config V) :
    0 ≤ gibbsWeight ω σ :=
  div_nonneg (Real.exp_pos _).le (SpinGlass.finitePartition_pos ω).le

theorem gibbsWeight_sum (ω : SpinGlass.Disorder V) : ∑ σ, gibbsWeight ω σ = 1 := by
  unfold gibbsWeight
  rw [← Finset.sum_div]
  exact div_self (SpinGlass.finitePartition_pos ω).ne'

theorem gibbsWeight_le_one (ω : SpinGlass.Disorder V) (σ : SpinGlass.Config V) :
    gibbsWeight ω σ ≤ 1 := by
  calc gibbsWeight ω σ ≤ ∑ τ, gibbsWeight ω τ :=
        Finset.single_le_sum (fun τ _ => gibbsWeight_nonneg ω τ) (Finset.mem_univ σ)
    _ = 1 := gibbsWeight_sum ω

theorem abs_gibbsWeight_mul_le (ω : SpinGlass.Disorder V) (σ : SpinGlass.Config V)
    (g : SpinGlass.Config V → ℝ) : |gibbsWeight ω σ * g σ| ≤ ∑ τ, |g τ| := by
  have h : |gibbsWeight ω σ * g σ| ≤ |g σ| := by
    rw [abs_mul, abs_of_nonneg (gibbsWeight_nonneg ω σ)]
    exact mul_le_of_le_one_left (abs_nonneg _) (gibbsWeight_le_one ω σ)
  exact h.trans (Finset.single_le_sum (fun τ _ => abs_nonneg (g τ)) (Finset.mem_univ σ))

theorem abs_finiteGibbsMean_le (ω : SpinGlass.Disorder V) (g : SpinGlass.Config V → ℝ) :
    |SpinGlass.finiteGibbsMean ω g| ≤ ∑ τ, |g τ| := by
  rw [finiteGibbsMean_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [abs_mul, abs_of_nonneg (gibbsWeight_nonneg ω σ)]
  exact mul_le_of_le_one_left (abs_nonneg _) (gibbsWeight_le_one ω σ)

theorem finiteGibbsMean_indicator (ω : SpinGlass.Disorder V) (σ : SpinGlass.Config V) :
    SpinGlass.finiteGibbsMean ω (fun τ => if τ = σ then 1 else 0) = gibbsWeight ω σ := by
  rw [finiteGibbsMean_eq_sum]
  simp

omit [Fintype V] in
theorem continuous_sumElim :
    Continuous (fun z : (SpinGlass.Bond V → ℝ) × (V → ℝ) => (Sum.elim z.1 z.2 : SpinGlass.Disorder V)) := by
  refine continuous_pi fun i => ?_
  cases i with
  | inl e => exact (continuous_apply e).comp continuous_fst
  | inr x => exact (continuous_apply x).comp continuous_snd

theorem continuous_finiteExponent (σ : SpinGlass.Config V) :
    Continuous (fun ω : SpinGlass.Disorder V => SpinGlass.finiteExponent ω σ) := by
  unfold SpinGlass.finiteExponent SpinGlass.fieldValue
  fun_prop

theorem continuous_gibbsWeight (σ : SpinGlass.Config V) :
    Continuous (fun z : (SpinGlass.Bond V → ℝ) × (V → ℝ) => gibbsWeight (Sum.elim z.1 z.2) σ) := by
  have hE : Continuous (fun z : (SpinGlass.Bond V → ℝ) × (V → ℝ) =>
      SpinGlass.finiteExponent (Sum.elim z.1 z.2) σ) :=
    (continuous_finiteExponent σ).comp continuous_sumElim
  have hZ : Continuous (fun z : (SpinGlass.Bond V → ℝ) × (V → ℝ) =>
      SpinGlass.finitePartition (Sum.elim z.1 z.2)) := by
    unfold SpinGlass.finitePartition
    exact continuous_finsetSum _ fun τ _ => Real.continuous_exp.comp
      ((continuous_finiteExponent τ).comp continuous_sumElim)
  unfold gibbsWeight
  exact (Real.continuous_exp.comp hE).div hZ fun z => (SpinGlass.finitePartition_pos _).ne'

theorem measurable_finiteGibbsMean (g : SpinGlass.Config V → ℝ) :
    Measurable (fun z : (SpinGlass.Bond V → ℝ) × (V → ℝ) =>
      SpinGlass.finiteGibbsMean (Sum.elim z.1 z.2) g) := by
  have hsum : Continuous (fun z : (SpinGlass.Bond V → ℝ) × (V → ℝ) =>
      ∑ τ, gibbsWeight (Sum.elim z.1 z.2) τ * g τ) :=
    continuous_finsetSum _ fun τ _ => (continuous_gibbsWeight τ).mul continuous_const
  have heq : (fun z : (SpinGlass.Bond V → ℝ) × (V → ℝ) =>
      SpinGlass.finiteGibbsMean (Sum.elim z.1 z.2) g) =
      fun z => ∑ τ, gibbsWeight (Sum.elim z.1 z.2) τ * g τ :=
    funext fun z => finiteGibbsMean_eq_sum _ g
  rw [heq]
  exact hsum.measurable

theorem measurable_gibbsWeight_slice (b : SpinGlass.Bond V → ℝ) (σ : SpinGlass.Config V) :
    Measurable (fun y : V → ℝ => gibbsWeight (Sum.elim b y) σ) :=
  ((continuous_gibbsWeight σ).comp (continuous_const.prodMk continuous_id)).measurable

theorem measurable_finiteGibbsMean_slice (b : SpinGlass.Bond V → ℝ) (g : SpinGlass.Config V → ℝ) :
    Measurable (fun y : V → ℝ => SpinGlass.finiteGibbsMean (Sum.elim b y) g) := by
  let G : (V → ℝ) → (SpinGlass.Bond V → ℝ) × (V → ℝ) := fun y => (b, y)
  have h2 : Measurable G := measurable_prodMk_left
  have h3 := (measurable_finiteGibbsMean g).comp h2
  exact h3

theorem integrable_gibbsWeight_slice (b : SpinGlass.Bond V → ℝ) (σ : SpinGlass.Config V)
    (μ : Measure (V → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun y : V → ℝ => gibbsWeight (Sum.elim b y) σ) μ :=
  (integrable_const (1 : ℝ)).mono' (measurable_gibbsWeight_slice b σ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gibbsWeight_nonneg _ _)]
      exact gibbsWeight_le_one _ _)

end Gibbs

section Kernel

variable {V : Type} [Fintype V]

theorem gridKernel_integral (hGK : SpinGlass.BP.GRID0.GridKernel) (p : SpinGlass.BP.GRID0.Trial V)
    (hp : p.Valid) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (b : SpinGlass.Bond V → ℝ) (x : V → ℝ) :
    IsProbabilityMeasure (p.transitionLaw b q 1 x) ∧
    ∀ h : (V → ℝ) → ℝ, Measurable h → (∃ C : ℝ, ∀ y, |h y| ≤ C) →
      Integrable h (p.transitionLaw b q 1 x) ∧
        p.transition b q 1 x h = ∫ y, h y ∂(p.transitionLaw b q 1 x) := by
  have h1 : (1 : ℝ) ∈ Icc q 1 := ⟨hq.2, le_rfl⟩
  exact ((hGK.2.2 V p hp).1 q hq 1 h1).2 b x

theorem continuation_integral (hGK : SpinGlass.BP.GRID0.GridKernel)
    (hCT : SpinGlass.BP.GC.ContinuationThroughTerminal)
    (p : SpinGlass.BP.GRID0.Trial V) (hp : p.Valid) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1)
    (b : SpinGlass.Bond V → ℝ) (x : V → ℝ) (g : SpinGlass.Config V → ℝ) :
    p.continuation b q x g =
      ∫ y, SpinGlass.finiteGibbsMean (Sum.elim b y) g ∂(p.transitionLaw b q 1 x) := by
  rw [hCT V p hp q hq b x g]
  exact ((gridKernel_integral hGK p hp q hq b x).2 _
    (measurable_finiteGibbsMean_slice b g)
    ⟨∑ τ, |g τ|, fun y => abs_finiteGibbsMean_le _ g⟩).2

theorem continuation_measurable (hGK : SpinGlass.BP.GRID0.GridKernel)
    (hKA : SpinGlass.BP.GC.KernelAction) (hCT : SpinGlass.BP.GC.ContinuationThroughTerminal)
    (p : SpinGlass.BP.GRID0.Trial V) (hp : p.Valid) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1)
    (g : SpinGlass.Config V → ℝ) :
    Measurable (fun bx : (SpinGlass.Bond V → ℝ) × (V → ℝ) => p.continuation bx.1 q bx.2 g) := by
  have key := (hKA hGK V p hp q hq 1 ⟨hq.2, le_rfl⟩).1
    (fun b y => SpinGlass.finiteGibbsMean (Sum.elim b y) g) (∑ τ, |g τ|)
    (measurable_finiteGibbsMean g) (fun b y => abs_finiteGibbsMean_le _ g)
  have heq : (fun bx : (SpinGlass.Bond V → ℝ) × (V → ℝ) => p.continuation bx.1 q bx.2 g) =
      fun bx => p.transition bx.1 q 1 bx.2
        ((fun b y => SpinGlass.finiteGibbsMean (Sum.elim b y) g) bx.1) :=
    funext fun bx => hCT V p hp q hq bx.1 bx.2 g
  rw [heq]
  exact key.1

theorem continuationWeight_eq (hGK : SpinGlass.BP.GRID0.GridKernel)
    (hCT : SpinGlass.BP.GC.ContinuationThroughTerminal)
    (p : SpinGlass.BP.GRID0.Trial V) (hp : p.Valid) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1)
    (b : SpinGlass.Bond V → ℝ) (x : V → ℝ) (σ : SpinGlass.Config V) :
    SpinGlass.BP.GC.continuationWeight p b q x σ =
      ∫ y, gibbsWeight (Sum.elim b y) σ ∂(p.transitionLaw b q 1 x) := by
  unfold SpinGlass.BP.GC.continuationWeight
  rw [continuation_integral hGK hCT p hp q hq b x]
  simp only [finiteGibbsMean_indicator]

end Kernel

theorem main : SpinGlass.BP.GC.ContinuationWeights := by
  unfold SpinGlass.BP.GC.ContinuationWeights
  intro hGK hKA hCT V _ p hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq g
    exact continuation_measurable hGK hKA hCT p hp q hq g
  · intro q hq b x σ
    rw [continuationWeight_eq hGK hCT p hp q hq b x σ]
    exact integral_nonneg fun y => gibbsWeight_nonneg _ _
  · intro q hq b x
    have hprob : IsProbabilityMeasure (p.transitionLaw b q 1 x) :=
      (gridKernel_integral hGK p hp q hq b x).1
    have hw : ∀ σ, SpinGlass.BP.GC.continuationWeight p b q x σ =
        ∫ y, gibbsWeight (Sum.elim b y) σ ∂(p.transitionLaw b q 1 x) :=
      fun σ => continuationWeight_eq hGK hCT p hp q hq b x σ
    rw [Finset.sum_congr rfl (fun σ _ => hw σ),
      ← integral_finsetSum _ (fun σ _ => integrable_gibbsWeight_slice b σ (p.transitionLaw b q 1 x))]
    simp only [gibbsWeight_sum]
    simp
  · intro q hq b x f
    have hprob : IsProbabilityMeasure (p.transitionLaw b q 1 x) :=
      (gridKernel_integral hGK p hp q hq b x).1
    rw [continuation_integral hGK hCT p hp q hq b x f]
    simp_rw [finiteGibbsMean_eq_sum]
    rw [integral_finsetSum _ (fun σ _ =>
      (integrable_gibbsWeight_slice b σ (p.transitionLaw b q 1 x)).mul_const (f σ))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [continuationWeight_eq hGK hCT p hp q hq b x σ, integral_mul_const]

end

end SpinGlass.W.GC006
