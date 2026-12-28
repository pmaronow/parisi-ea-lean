module
public import Parisi.WeakLaws.Statements.Density

namespace Parisi.WeakLaws.Proofs

open MeasureTheory Filter

private theorem integrable_of_continuousMap {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] (μ : Parisi.Law X) (f : C(X, ℝ)) :
    Integrable (fun x => f x) μ.toMeasure :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem norm_apply_le_norm' {X : Type} [TopologicalSpace X] [CompactSpace X]
    (h : C(X, ℝ)) (x : X) : ‖h x‖ ≤ ‖h‖ :=
  ContinuousMap.norm_coe_le_norm h x

public theorem wlIntegralDist : Parisi.wlIntegralDistStatement := by
  intro X _ _ _ _ _ μ g f
  rw [Real.dist_eq, ← integral_sub (integrable_of_continuousMap μ g)
    (integrable_of_continuousMap μ f)]
  have hbound : ∀ x, ‖(g - f) x‖ ≤ ‖g - f‖ := fun x => norm_apply_le_norm' (g - f) x
  have key := norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
    (f := fun x => g x - f x) (C := ‖g - f‖)
    (Eventually.of_forall fun x => by
      have := hbound x
      rwa [ContinuousMap.sub_apply] at this)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at key
  exact key

end Parisi.WeakLaws.Proofs
