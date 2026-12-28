module
public import Parisi.Typical.Statements.Density

namespace Parisi.Typical.Proofs

open scoped NNReal

private lemma affine_dist_lipschitz {X : Type} [MetricSpace X] (x : X) (c a : ℝ) :
    LipschitzWith ‖a‖₊ (fun z : X => c + a * dist x z) := by
  refine LipschitzWith.of_dist_le_mul fun z1 z2 => ?_
  show dist (c + a * dist x z1) (c + a * dist x z2) ≤ ((‖a‖₊ : ℝ≥0) : ℝ) * dist z1 z2
  have hT : |dist x z1 - dist x z2| ≤ dist z1 z2 :=
    abs_sub_le_iff.2 ⟨by linarith [dist_triangle x z2 z1, dist_comm z1 z2],
      by linarith [dist_triangle x z1 z2, dist_comm z1 z2]⟩
  rw [Real.dist_eq, show c + a * dist x z1 - (c + a * dist x z2)
    = a * (dist x z1 - dist x z2) by ring, abs_mul, coe_nnnorm, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hT (abs_nonneg a)

private lemma exists_affine {X : Type} [MetricSpace X] (x : X) (c a : ℝ) :
    ∃ f : C(X, ℝ), (∃ K : ℝ≥0, LipschitzWith K f) ∧ ∀ z, f z = c + a * dist x z :=
  ⟨⟨fun z => c + a * dist x z, (affine_dist_lipschitz x c a).continuous⟩,
    ⟨‖a‖₊, affine_dist_lipschitz x c a⟩, fun _ => rfl⟩

public theorem TypicalInterpolate : Parisi.TypicalInterpolateStatement := by
  unfold Parisi.TypicalInterpolateStatement Set.SeparatesPointsStrongly
  intro X _ v x y
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨f, hf, hfz⟩ := exists_affine x (v x) 0
    refine ⟨f, hf, ?_, ?_⟩ <;> simp [hfz]
  · have hd : dist x y ≠ 0 := dist_ne_zero.mpr hxy
    obtain ⟨f, hf, hfz⟩ := exists_affine x (v x) ((v y - v x) / dist x y)
    refine ⟨f, hf, ?_, ?_⟩
    · rw [hfz]; simp
    · rw [hfz, div_mul_cancel₀ _ hd]; ring

end Parisi.Typical.Proofs
