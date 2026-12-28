module
public import Parisi.WeakLaws.Statements.Density

@[expose] public section
noncomputable section
open MeasureTheory TopologicalSpace Filter Topology
namespace Parisi.WeakLaws.Proofs

theorem cont_integrable_span {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] (μ : Parisi.Law X) (f : C(X, ℝ)) :
    Integrable (fun x => f x) μ.toMeasure :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_add_cont {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] (μ : Parisi.Law X) (f g : C(X, ℝ)) :
    ∫ x, (f + g) x ∂μ.toMeasure = ∫ x, f x ∂μ.toMeasure + ∫ x, g x ∂μ.toMeasure := by
  simp only [ContinuousMap.add_apply]
  exact integral_add (cont_integrable_span μ f) (cont_integrable_span μ g)

theorem integral_zero_cont {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] (μ : Parisi.Law X) :
    ∫ x, (0 : C(X, ℝ)) x ∂μ.toMeasure = 0 := by
  simp only [ContinuousMap.zero_apply, integral_zero]

theorem integral_smul_cont {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] (μ : Parisi.Law X) (a : ℝ) (f : C(X, ℝ)) :
    ∫ x, (a • f) x ∂μ.toMeasure = a * ∫ x, f x ∂μ.toMeasure := by
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  exact integral_const_mul a (fun x => f x)

theorem wlTest_span_of_gen {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] (P : Dim → Parisi.Law X) (Q : Parisi.Law X)
    (S : Set C(X, ℝ)) (hS : ∀ f ∈ S, Parisi.wlTest P Q f) (g : C(X, ℝ))
    (hg : g ∈ Submodule.span ℝ S) : Parisi.wlTest P Q g := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero =>
    unfold Parisi.wlTest
    simp only [ContinuousMap.zero_apply, integral_zero]
    exact tendsto_const_nhds
  | add x y _ _ hx hy =>
    unfold Parisi.wlTest at hx hy ⊢
    simp only [integral_add_cont]
    exact hx.add hy
  | smul a x _ hx =>
    unfold Parisi.wlTest at hx ⊢
    simp only [integral_smul_cont]
    exact hx.const_mul a

public theorem wlSpan : Parisi.wlSpanStatement := by
  unfold Parisi.wlSpanStatement
  intro X _ _ _ _ _ P Q S hS g hg
  exact wlTest_span_of_gen P Q S hS g hg

end Parisi.WeakLaws.Proofs
