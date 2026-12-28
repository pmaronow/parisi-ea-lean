-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC022

open MeasureTheory Set
open scoped Matrix ComplexOrder
open SpinGlass.BP.GRID0 SpinGlass.BP.GC

noncomputable section

theorem posSemidef_integral {V : Type} [Fintype V] (μ : Measure (V → ℝ)) [IsProbabilityMeasure μ]
    (F : (V → ℝ) → Matrix V V ℝ) (hF : ∀ i j, Measurable (fun y ↦ F y i j))
    (hb : ∀ i j, ∃ C : ℝ, ∀ y, |F y i j| ≤ C) (hpsd : ∀ y, (F y).PosSemidef) :
    (Matrix.of fun i j ↦ ∫ y, F y i j ∂μ).PosSemidef := by
  have hint : ∀ i j, Integrable (fun y ↦ F y i j) μ := by
    intro i j
    obtain ⟨C, hC⟩ := hb i j
    exact (integrable_const C).mono' (hF i j).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa using hC y)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    have hfun : (fun y ↦ F y j i) = (fun y ↦ F y i j) := funext fun y ↦ by
      have h := (hpsd y).1.apply i j
      simpa using h
    simp only [Matrix.of_apply, star_trivial]
    rw [hfun]
  · have hg : ∀ y, 0 ≤ ∑ i, ∑ j, x i * (F y i j * x j) := by
      intro y
      have h := (hpsd y).dotProduct_mulVec_nonneg x
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h
    have key : ∫ y, ∑ i, ∑ j, x i * (F y i j * x j) ∂μ =
        star x ⬝ᵥ (Matrix.of (fun i j ↦ ∫ y, F y i j ∂μ) *ᵥ x) := by
      rw [integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ ((hint i j).mul_const (x j)).const_mul (x i)]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ ((hint i j).mul_const (x j)).const_mul (x i)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_mul_const]
    rw [← key]
    exact integral_nonneg fun y ↦ hg y

theorem main : SpinGlass.BP.GC.ConditionalMatrixPositivity := by
  unfold SpinGlass.BP.GC.ConditionalMatrixPositivity
  rintro ⟨-, -, hK⟩ V _ p hp ⟨B, hB⟩ hcov q hq b x

  obtain ⟨hA, -, -, -, -, -, -, -, hcont, -⟩ := hK V p hp
  have hmeas1 : ∀ i j, Measurable (fun y ↦ p.covariance b 1 y i j) := fun i j =>
    (hcov.measurable 1 ⟨zero_le_one, le_rfl⟩ i j).comp (measurable_const.prodMk measurable_id)
  have part1 : (Matrix.of fun i j ↦ p.transition b q 1 x (fun y ↦ p.covariance b 1 y i j)).PosSemidef := by
    have hmu := (hA q hq 1 ⟨hq.2, le_rfl⟩).2 b x
    have := hmu.1
    have hEq : ∀ i j, p.transition b q 1 x (fun y ↦ p.covariance b 1 y i j) =
        ∫ y, p.covariance b 1 y i j ∂(p.transitionLaw b q 1 x) := fun i j =>
      (hmu.2 _ (hmeas1 i j) ⟨2, fun y ↦ hcov.bounded 1 ⟨zero_le_one, le_rfl⟩ b y i j⟩).2
    have hM : (Matrix.of fun i j ↦ p.transition b q 1 x (fun y ↦ p.covariance b 1 y i j)) =
        Matrix.of fun i j ↦ ∫ y, p.covariance b 1 y i j ∂(p.transitionLaw b q 1 x) := by
      ext i j
      simp only [Matrix.of_apply]
      exact hEq i j
    rw [hM]
    exact posSemidef_integral _ (fun y ↦ p.covariance b 1 y) hmeas1
      (fun i j ↦ ⟨2, fun y ↦ hcov.bounded 1 ⟨zero_le_one, le_rfl⟩ b y i j⟩)
      (fun y ↦ hcov.posSemidef 1 ⟨zero_le_one, le_rfl⟩ b y)
  have part2 : ∀ s ∈ Icc q 1, (Matrix.of fun i j ↦ conditionalHessianSquare p b q x i j s).PosSemidef := by
    intro s hs
    have hs0 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq.1 hs.1, hs.2⟩

    have hc : Continuous (fun y ↦ p.hessian b s y) := by
      have hg : Continuous (fun y : V → ℝ ↦ (s, (b, y))) := by fun_prop
      have T := hcont.comp_continuous hg (fun y ↦ ⟨hs0, mem_univ _⟩)
      exact (continuous_snd.comp continuous_snd).comp T
    have hentry : ∀ i j, Continuous (fun y ↦ p.hessian b s y i j) := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp hc)
    have hFc : ∀ i j, Continuous (fun y ↦ (p.hessian b s y * p.hessian b s y) i j) := fun i j =>
      (hc.matrix_mul hc).matrix_elem i j
    have hFm : ∀ i j, Measurable (fun y ↦ (p.hessian b s y * p.hessian b s y) i j) :=
      fun i j => (hFc i j).measurable
    have hbd : ∀ i j, ∃ C : ℝ, ∀ y, |(p.hessian b s y * p.hessian b s y) i j| ≤ C := by
      intro i j
      refine ⟨Fintype.card V * (B * B), fun y ↦ ?_⟩
      rw [Matrix.mul_apply]
      calc |∑ k, p.hessian b s y i k * p.hessian b s y k j|
          ≤ ∑ k, |p.hessian b s y i k * p.hessian b s y k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : V, B * B := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul ((hB s hs0 b y).2 i k) ((hB s hs0 b y).2 k j) (abs_nonneg _)
            (le_trans (abs_nonneg _) ((hB s hs0 b y).2 i k))
        _ = Fintype.card V * (B * B) := by simp
    have hpsd : ∀ y, (p.hessian b s y * p.hessian b s y).PosSemidef := fun y => by
      have hh := (hB s hs0 b y).1
      have h := Matrix.posSemidef_conjTranspose_mul_self (p.hessian b s y)
      rwa [hh.eq] at h
    have hmu := (hA q hq s hs).2 b x
    have := hmu.1
    have hEq : ∀ i j, p.transition b q s x (fun y ↦ (p.hessian b s y * p.hessian b s y) i j) =
        ∫ y, (p.hessian b s y * p.hessian b s y) i j ∂(p.transitionLaw b q s x) := fun i j =>
      (hmu.2 _ (hFm i j) (hbd i j)).2
    have hM : (Matrix.of fun i j ↦ conditionalHessianSquare p b q x i j s) =
        Matrix.of fun i j ↦ ∫ y, (p.hessian b s y * p.hessian b s y) i j ∂(p.transitionLaw b q s x) := by
      ext i j
      simp only [Matrix.of_apply, conditionalHessianSquare]
      exact hEq i j
    rw [hM]
    exact posSemidef_integral _ (fun y ↦ p.hessian b s y * p.hessian b s y) hFm hbd hpsd
  exact ⟨part1, part2⟩

end

end SpinGlass.W.GC022
