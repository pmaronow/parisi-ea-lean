-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS029

open MeasureTheory Matrix Set
open SpinGlass.BP.GS
open scoped Classical

noncomputable section

theorem integral_posSemidef {Y : Type*} [MeasurableSpace Y] {V : Type} [Fintype V]
    (μ : Measure Y) [IsProbabilityMeasure μ] (H : Y → Matrix V V ℝ) (M : Matrix V V ℝ)
    (hM : ∀ i j, M i j = ∫ y, H y i j ∂μ)
    (hint : ∀ i j, Integrable (fun y ↦ H y i j) μ)
    (hpsd : ∀ y, (H y).PosSemidef) : M.PosSemidef := by
  have hherm : M.IsHermitian := by
    ext i j
    rw [conjTranspose_apply, hM, hM]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simpa using (hpsd y).1.apply i j
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun x ↦ ?_⟩
  have hterm : ∀ i j, Integrable (fun y ↦ x i * H y i j * x j) μ :=
    fun i j ↦ ((hint i j).const_mul (x i)).mul_const (x j)
  have key : ∫ y, ∑ i, ∑ j, x i * H y i j * x j ∂μ = ∑ i, ∑ j, x i * M i j * x j := by
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hterm i j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ (fun j _ ↦ hterm i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, integral_const_mul, hM]
  have hform : ∀ N : Matrix V V ℝ, star x ⬝ᵥ (N *ᵥ x) = ∑ i, ∑ j, x i * N i j * x j := by
    intro N
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hform M, ← key]
  apply integral_nonneg
  intro y
  have h0 := (hpsd y).dotProduct_mulVec_nonneg x
  rw [hform] at h0
  exact h0

theorem main : SpinGlass.BP.GS.ConditionalHessianOrder := by
  intro hK hC hHSB hHTB V inst p hp q hq r hr b x
  have hr0 : r ∈ Icc (0 : ℝ) 1 := ⟨hq.1.trans hr.1, hr.2⟩
  have hkern := (hK.2.2 V p hp).1 q hq r hr
  have : IsProbabilityMeasure (p.transitionLaw b q r x) := (hkern.2 b x).1
  have hrep : ∀ f : (V → ℝ) → ℝ, Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      p.transition b q r x f = ∫ y, f y ∂(p.transitionLaw b q r x) :=
    fun f hf hb ↦ ((hkern.2 b x).2 f hf hb).2
  have hintg : ∀ f : (V → ℝ) → ℝ, Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      Integrable f (p.transitionLaw b q r x) :=
    fun f hf hb ↦ ((hkern.2 b x).2 f hf hb).1
  obtain ⟨hcont, hbd⟩ := hHTB hK hC hHSB V p hp r hr0
  set R : ℝ := (Fintype.card V : ℝ) with hR
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hHc : Continuous (fun y : V → ℝ ↦ p.hessian b r y) :=
    hcont.comp (Continuous.prodMk continuous_const continuous_id)
  have hHm : ∀ i j, Measurable (fun y : V → ℝ ↦ p.hessian b r y i j) :=
    fun i j ↦ (hHc.matrix_elem i j).measurable
  have hHb : ∀ i j (y : V → ℝ), |p.hessian b r y i j| ≤ R :=
    fun i j y ↦ (hbd b y).2.2 i j
  have hHHc : Continuous (fun y : V → ℝ ↦ p.hessian b r y * p.hessian b r y) :=
    hHc.matrix_mul hHc
  have hHHm : ∀ i j, Measurable (fun y : V → ℝ ↦ (p.hessian b r y * p.hessian b r y) i j) :=
    fun i j ↦ (hHHc.matrix_elem i j).measurable
  have hHHb : ∀ i j (y : V → ℝ), |(p.hessian b r y * p.hessian b r y) i j| ≤ (Fintype.card V : ℝ) * (R * R) := by
    intro i j y
    rw [Matrix.mul_apply]
    calc |∑ k, p.hessian b r y i k * p.hessian b r y k j|
        ≤ ∑ k, |p.hessian b r y i k * p.hessian b r y k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : V, R * R := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hHb i k y) (hHb k j y) (abs_nonneg _) hR0
      _ = (Fintype.card V : ℝ) * (R * R) := by simp [hR]
  have hint1 : ∀ i j, Integrable (fun y ↦ p.hessian b r y i j) (p.transitionLaw b q r x) :=
    fun i j ↦ hintg _ (hHm i j) ⟨R, hHb i j⟩
  have hint2 : ∀ i j, Integrable (fun y ↦ (p.hessian b r y * p.hessian b r y) i j)
      (p.transitionLaw b q r x) :=
    fun i j ↦ hintg _ (hHHm i j) ⟨_, hHHb i j⟩

  have hM : ∀ i j, conditionalHessian p b q r x i j =
      ∫ y, p.hessian b r y i j ∂(p.transitionLaw b q r x) :=
    fun i j ↦ hrep _ (hHm i j) ⟨R, hHb i j⟩
  have hN : ∀ i j, conditionalHessianSquare p b q r x i j =
      ∫ y, (p.hessian b r y * p.hessian b r y) i j ∂(p.transitionLaw b q r x) :=
    fun i j ↦ hrep _ (hHHm i j) ⟨_, hHHb i j⟩

  have part1 : (conditionalHessian p b q r x).PosSemidef :=
    integral_posSemidef (p.transitionLaw b q r x) (fun y ↦ p.hessian b r y)
      (conditionalHessian p b q r x) hM hint1 (fun y ↦ (hbd b y).1)

  have hGeq : ∀ y i j, ((Fintype.card V : ℝ) • p.hessian b r y - p.hessian b r y * p.hessian b r y) i j
      = (Fintype.card V : ℝ) * p.hessian b r y i j - (p.hessian b r y * p.hessian b r y) i j := by
    intro y i j
    simp [Matrix.sub_apply, Matrix.smul_apply]
  have hGint : ∀ i j, Integrable (fun y ↦
      ((Fintype.card V : ℝ) • p.hessian b r y - p.hessian b r y * p.hessian b r y) i j)
      (p.transitionLaw b q r x) := by
    intro i j
    exact Integrable.congr (((hint1 i j).const_mul (Fintype.card V : ℝ)).sub (hint2 i j))
      (ae_of_all _ fun y ↦ (hGeq y i j).symm)
  have hGval : ∀ i j, ((Fintype.card V : ℝ) • conditionalHessian p b q r x
      - conditionalHessianSquare p b q r x) i j =
      ∫ y, ((Fintype.card V : ℝ) • p.hessian b r y - p.hessian b r y * p.hessian b r y) i j
        ∂(p.transitionLaw b q r x) := by
    intro i j
    change (Fintype.card V : ℝ) * conditionalHessian p b q r x i j
      - conditionalHessianSquare p b q r x i j = _
    simp_rw [hGeq]
    rw [integral_sub ((hint1 i j).const_mul _) (hint2 i j), integral_const_mul, hM, hN]
  have part2 : ((Fintype.card V : ℝ) • conditionalHessian p b q r x
      - conditionalHessianSquare p b q r x).PosSemidef :=
    integral_posSemidef (p.transitionLaw b q r x)
      (fun y ↦ (Fintype.card V : ℝ) • p.hessian b r y - p.hessian b r y * p.hessian b r y)
      _ hGval hGint (fun y ↦ (hbd b y).2.1)
  exact ⟨part1, part2⟩

end

end SpinGlass.W.GS029
