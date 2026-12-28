module
public import Parisi.Brascamp.Statements.Moments

namespace Parisi.Brascamp.Proofs

open Parisi Parisi.Local

private theorem dist_sq_eq_sqNorm_blRaw (I : Type) [Fintype I]
    (u v : EuclideanSpace ℝ I) :
    dist u v ^ 2 = sqNorm (blRaw I u - blRaw I v) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, ← map_sub]
  rfl

private theorem lip_iff_lipschitz_blRaw (I : Type) [Fintype I]
    (L : ℝ) (hL : 0 ≤ L) (f : (I → ℝ) → ℝ) :
    lip L f ↔ LipschitzWith L.toNNReal (f ∘ blRaw I) := by
  have hcoe : ((L.toNNReal : NNReal) : ℝ) = L := Real.coe_toNNReal L hL
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro h u v
    have hd : 0 ≤ L * dist u v := mul_nonneg hL dist_nonneg
    rw [Function.comp_apply, Function.comp_apply, Real.dist_eq, hcoe]
    apply abs_le_of_sq_le_sq _ hd
    rw [mul_pow, dist_sq_eq_sqNorm_blRaw]
    exact h (blRaw I u) (blRaw I v)
  · intro h x y
    have h1 := h ((blRaw I).symm x) ((blRaw I).symm y)
    rw [Function.comp_apply, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, Real.dist_eq, hcoe] at h1
    have h2 : (f x - f y) ^ 2 ≤ (L * dist ((blRaw I).symm x) ((blRaw I).symm y)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow, dist_sq_eq_sqNorm_blRaw, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply] at h2
    exact h2

public theorem blMetric : Parisi.blMetricStatement := by
  unfold Parisi.blMetricStatement
  intro I _ L f hL
  exact lip_iff_lipschitz_blRaw I L hL f

end Parisi.Brascamp.Proofs
