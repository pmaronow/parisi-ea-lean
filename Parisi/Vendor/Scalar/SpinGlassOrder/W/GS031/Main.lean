-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS031

open MeasureTheory Set
open scoped Matrix
open SpinGlass.BP.GRID0 SpinGlass.BP.GS

noncomputable section

theorem cumulative_mem_unit (η : OrderParameter) (t : ℝ) : cumulative η t ∈ Icc (0 : ℝ) 1 := by
  unfold cumulative
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h := prob_le_one (μ := (η : Measure (Icc (0 : ℝ) 1)))
    (s := {x : Icc (0 : ℝ) 1 | (x : ℝ) ≤ t})
  exact (ENNReal.toReal_mono ENNReal.one_ne_top h).trans (by simp)

theorem intervalIntegrable_sum_pointwise {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum s h

theorem intervalIntegral_finset_sum_eq {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ} :
    (∀ i ∈ s, IntervalIntegrable (f i) volume a b) →
      ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert k s hk ih =>
    intro h
    have hk' : IntervalIntegrable (f k) volume a b := h k (Finset.mem_insert_self k s)
    have hs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add hk' (intervalIntegrable_sum_pointwise s f hs), ih hs]

theorem dotProduct_mulVec_eq_sum {V : Type} [Fintype V] (M : Matrix V V ℝ) (v : V → ℝ) :
    v ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, v i * (M i j * v j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

theorem main : SpinGlass.BP.GS.CellConditionalHessianLower := by
  intro hCov hKernel hExp V _ p hp q u hCell hPSD r hr b x
  obtain ⟨hq0, hqu, hu1, -⟩ := hCell
  have hqI : q ∈ Icc (0 : ℝ) 1 := ⟨hq0, by linarith⟩
  have hqq : q ∈ Icc q 1 := ⟨le_rfl, hqI.2⟩
  have hcNonneg : 0 ≤ p.variances.2.1 := hp.2.1.2.1

  have hE : ∀ s ∈ Icc q 1, ∀ i j,
      IntervalIntegrable (fun t ↦ cumulative p.law t * conditionalHessianSquare p b q t x i j)
        volume q s ∧
      conditionalHessian p b q s x i j = p.hessian b q x i j -
        p.variances.2.1 * ∫ t in q..s, cumulative p.law t * conditionalHessianSquare p b q t x i j := by
    intro s hs i j
    obtain ⟨-, -, -, -, -, -, hEnt⟩ := (hCov hKernel V p hp).1 q hqI b x
    obtain ⟨-, hI, -, -, hD, -⟩ := hEnt s hs i j
    refine ⟨hI, ?_⟩
    simp only [conditionalHessian, conditionalHessianSquare] at hD ⊢
    linarith

  have hDq : ∀ i j, conditionalHessian p b q q x i j = p.hessian b q x i j := by
    intro i j
    rw [(hE q hqq i j).2, intervalIntegral.integral_same, mul_zero, sub_zero]
  have hDmat : conditionalHessian p b q q x = p.hessian b q x := Matrix.ext hDq
  have hDherm : (p.hessian b q x).IsHermitian := by
    rw [← hDmat]
    exact (hPSD q ⟨le_rfl, hqu.le⟩ b x).1.isHermitian

  have hquad : ∀ v : V → ℝ,
      Real.exp (-(p.variances.2.1 * (Fintype.card V : ℝ) * (r - q))) *
          (v ⬝ᵥ (p.hessian b q x *ᵥ v)) ≤ v ⬝ᵥ (conditionalHessian p b q r x *ᵥ v) := by
    intro v

    have hgEq : ∀ s, cumulative p.law s * (v ⬝ᵥ (conditionalHessianSquare p b q s x *ᵥ v)) =
        ∑ i, ∑ j, (v i * v j) * (cumulative p.law s * conditionalHessianSquare p b q s x i j) := by
      intro s
      rw [dotProduct_mulVec_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hgInt : ∀ s ∈ Icc q 1, IntervalIntegrable
        (fun t ↦ p.variances.2.1 * (cumulative p.law t * (v ⬝ᵥ (conditionalHessianSquare p b q t x *ᵥ v))))
        volume q s := by
      intro s hs
      simp only [hgEq]
      refine IntervalIntegrable.const_mul ?_ _
      refine intervalIntegrable_sum_pointwise _ _ fun i _ ↦ ?_
      refine intervalIntegrable_sum_pointwise _ _ fun j _ ↦ ?_
      exact (hE s hs i j).1.const_mul (v i * v j)

    have hintG : ∀ s ∈ Icc q 1,
        ∫ t in q..s, p.variances.2.1 * (cumulative p.law t *
            (v ⬝ᵥ (conditionalHessianSquare p b q t x *ᵥ v))) =
          p.variances.2.1 * ∑ i, ∑ j, v i * v j *
            ∫ t in q..s, cumulative p.law t * conditionalHessianSquare p b q t x i j := by
      intro s hs
      simp only [hgEq]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral_finset_sum_eq _ _ (fun i _ ↦ intervalIntegrable_sum_pointwise _ _
          (fun j _ ↦ (hE s hs i j).1.const_mul (v i * v j)))]
      refine congrArg (p.variances.2.1 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [intervalIntegral_finset_sum_eq _ _ (fun j _ ↦ (hE s hs i j).1.const_mul (v i * v j))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]

    have hrep : ∀ s ∈ Icc q 1, v ⬝ᵥ (conditionalHessian p b q s x *ᵥ v) =
        v ⬝ᵥ (p.hessian b q x *ᵥ v) - ∫ t in q..s, p.variances.2.1 *
          (cumulative p.law t * (v ⬝ᵥ (conditionalHessianSquare p b q t x *ᵥ v))) := by
      intro s hs
      rw [hintG s hs, dotProduct_mulVec_eq_sum, dotProduct_mulVec_eq_sum]
      calc ∑ i, ∑ j, v i * (conditionalHessian p b q s x i j * v j)
          = ∑ i, ∑ j, (v i * (p.hessian b q x i j * v j) -
              p.variances.2.1 * (v i * v j * ∫ t in q..s,
                cumulative p.law t * conditionalHessianSquare p b q t x i j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [(hE s hs i j).2]
            ring
        _ = ∑ i, ∑ j, v i * (p.hessian b q x i j * v j) -
              p.variances.2.1 * ∑ i, ∑ j, v i * v j * ∫ t in q..s,
                cumulative p.law t * conditionalHessianSquare p b q t x i j := by
            simp only [Finset.sum_sub_distrib, Finset.mul_sum]

    have hbound : ∀ s ∈ Icc q u,
        p.variances.2.1 * (cumulative p.law s * (v ⬝ᵥ (conditionalHessianSquare p b q s x *ᵥ v))) ≤
          (p.variances.2.1 * (Fintype.card V : ℝ)) * (v ⬝ᵥ (conditionalHessian p b q s x *ᵥ v)) := by
      intro s hs
      have hsI : s ∈ Icc q 1 := ⟨hs.1, hs.2.trans hu1⟩
      have hNH := (hPSD s hs b x).2.dotProduct_mulVec_nonneg v
      have hH := (hPSD s hs b x).1.dotProduct_mulVec_nonneg v
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        star_trivial, smul_eq_mul] at hNH
      simp only [star_trivial] at hH
      have hcum := cumulative_mem_unit p.law s
      have hQS : v ⬝ᵥ (conditionalHessianSquare p b q s x *ᵥ v) ≤
          (Fintype.card V : ℝ) * (v ⬝ᵥ (conditionalHessian p b q s x *ᵥ v)) := by
        linarith
      have hc1 : 0 ≤ p.variances.2.1 * cumulative p.law s :=
        mul_nonneg hcNonneg hcum.1
      have hc2 : 0 ≤ p.variances.2.1 * (Fintype.card V : ℝ) * (v ⬝ᵥ (conditionalHessian p b q s x *ᵥ v)) :=
        mul_nonneg (mul_nonneg hcNonneg (Nat.cast_nonneg _)) hH
      nlinarith [mul_le_mul_of_nonneg_left hQS hc1,
        mul_nonneg hc2 (sub_nonneg.2 hcum.2)]

    have hcmp := hExp (fun s ↦ v ⬝ᵥ (conditionalHessian p b q s x *ᵥ v))
      (fun s ↦ p.variances.2.1 * (cumulative p.law s * (v ⬝ᵥ (conditionalHessianSquare p b q s x *ᵥ v))))
      q u (p.variances.2.1 * (Fintype.card V : ℝ)) hqu.le
      (hgInt u ⟨hqu.le, hu1⟩)
      (by
        intro s hs
        show v ⬝ᵥ (conditionalHessian p b q s x *ᵥ v) =
          v ⬝ᵥ (conditionalHessian p b q q x *ᵥ v) - ∫ t in q..s, p.variances.2.1 *
            (cumulative p.law t * (v ⬝ᵥ (conditionalHessianSquare p b q t x *ᵥ v)))
        rw [hrep s ⟨hs.1, hs.2.trans hu1⟩, hrep q hqq, intervalIntegral.integral_same]
        ring)
      hbound r hr
    beta_reduce at hcmp
    rw [hDmat] at hcmp
    exact hcmp

  have hHr := (hPSD r hr b x).1
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
  · exact hHr.isHermitian.sub (hDherm.smul (IsSelfAdjoint.all _))
  · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    linarith [hquad v]

end

end SpinGlass.W.GS031
