module
public import Parisi.Brascamp.Statements.Limit

namespace Parisi.Brascamp.Proofs

open Parisi Parisi.Local
open scoped ContDiff

private lemma blDir_fderiv_comp {I : Type} [Fintype I] (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (u : EuclideanSpace ℝ I) :
    fderiv ℝ (f ∘ blRaw I) u =
      (fderiv ℝ f (blRaw I u)).comp (blRaw I : EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) := by
  have h1 : HasFDerivAt f (fderiv ℝ f (blRaw I u)) (blRaw I u) :=
    ((hf.differentiable (by simp)) (blRaw I u)).hasFDerivAt
  have h2 : HasFDerivAt (blRaw I : EuclideanSpace ℝ I → (I → ℝ))
      (blRaw I : EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) u :=
    (blRaw I : EuclideanSpace ℝ I →L[ℝ] (I → ℝ)).hasFDerivAt
  exact (h1.comp u h2).fderiv

private lemma blDir_norm_sq {I : Type} [Fintype I] (v : I → ℝ) :
    ‖(blRaw I).symm v‖ ^ 2 = Parisi.Local.sqNorm v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Parisi.Local.sqNorm, blRaw]

private lemma blDir_core {I : Type} [Fintype I] (L : ℝ) (f : (I → ℝ) → ℝ) (hL : 0 ≤ L)
    (hf : ContDiff ℝ ∞ f) (hlip : LipschitzWith L.toNNReal (f ∘ blRaw I)) (x v : I → ℝ) :
    (fderiv ℝ f x v) ^ 2 ≤ L ^ 2 * Parisi.Local.sqNorm v := by
  have hbound : ‖fderiv ℝ (f ∘ blRaw I) ((blRaw I).symm x)‖ ≤ (L.toNNReal : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ hlip
  have hLnn : (L.toNNReal : ℝ) = L := Real.coe_toNNReal L hL
  rw [hLnn] at hbound
  have hval : fderiv ℝ f x v =
      fderiv ℝ (f ∘ blRaw I) ((blRaw I).symm x) ((blRaw I).symm v) := by
    rw [blDir_fderiv_comp f hf ((blRaw I).symm x)]
    simp
  have hle : |fderiv ℝ f x v| ≤ L * ‖(blRaw I).symm v‖ := by
    rw [hval, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (f ∘ blRaw I) ((blRaw I).symm x) ((blRaw I).symm v)‖
        ≤ ‖fderiv ℝ (f ∘ blRaw I) ((blRaw I).symm x)‖ * ‖(blRaw I).symm v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * ‖(blRaw I).symm v‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  have h0 : 0 ≤ |fderiv ℝ f x v| := abs_nonneg _
  calc (fderiv ℝ f x v) ^ 2 = |fderiv ℝ f x v| ^ 2 := (sq_abs _).symm
    _ ≤ (L * ‖(blRaw I).symm v‖) ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ = L ^ 2 * Parisi.Local.sqNorm v := by rw [mul_pow, blDir_norm_sq]

public theorem blDirection : Parisi.blDirectionStatement := by
  intro I _ L f hL hf hlip x v
  exact blDir_core L f hL hf hlip x v

end Parisi.Brascamp.Proofs
