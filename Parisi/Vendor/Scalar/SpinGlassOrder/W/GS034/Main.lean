-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS034

open MeasureTheory Set
open scoped Matrix
open SpinGlass.BP.GRID0 SpinGlass.BP.GS

noncomputable section

theorem abs_trace_mul_self_le {V : Type} [Fintype V] (D : Matrix V V ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hD : ∀ i j, |D i j| ≤ R) :
    |Matrix.trace (D * D)| ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (R * R)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  calc |∑ i, ∑ k, D i k * D k i| ≤ ∑ i, |∑ k, D i k * D k i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : V, (Fintype.card V : ℝ) * (R * R) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ k, |D i k * D k i| ≤ ∑ _k : V, R * R := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hD i k) (hD k i) (abs_nonneg _) hR
        _ = (Fintype.card V : ℝ) * (R * R) := by simp
    _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (R * R)) := by simp

theorem posSemidef_real_smul {V : Type} [Fintype V] (a : ℝ) (M : Matrix V V ℝ) (ha : 0 ≤ a)
    (hM : M.PosSemidef) : (a • M).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · have h := hM.1
    unfold Matrix.IsHermitian at h ⊢
    rw [Matrix.conjTranspose_smul, h]
    simp
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg ha (hM.dotProduct_mulVec_nonneg x)

theorem main : SpinGlass.BP.GS.ConditionalTraceSquareLower := by
  unfold SpinGlass.BP.GS.ConditionalTraceSquareLower
  intro hK hCov hSq hTrace hJensen hTests V _ p hp q u hcell hlow r hr b x

  have hq0 : q ∈ Icc (0 : ℝ) 1 := ⟨hcell.1, by linarith [hcell.2.1, hcell.2.2.1]⟩
  have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq0.1 hr.1, le_trans hr.2 hcell.2.2.1⟩
  have hrq : r ∈ Icc q 1 := ⟨hr.1, hr1.2⟩

  have hkern := (hK.2.2 V p hp).1 q hq0 r hrq
  have hprob : IsProbabilityMeasure (p.transitionLaw b q r x) := (hkern.2 b x).1
  have hint : ∀ f : (V → ℝ) → ℝ, Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      Integrable f (p.transitionLaw b q r x) :=
    fun f hf hC => ((hkern.2 b x).2 f hf hC).1
  have hT : ∀ f : (V → ℝ) → ℝ, Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      p.transition b q r x f = ∫ y, f y ∂(p.transitionLaw b q r x) :=
    fun f hf hC => ((hkern.2 b x).2 f hf hC).2

  have hTr := hTests hK hCov hSq V p hp r hr1
  have hTq := hTests hK hCov hSq V p hp q hq0
  have hcontr : Continuous (fun y : V → ℝ ↦ p.hessian b r y) :=
    hTr.1.comp (Continuous.prodMk continuous_const continuous_id)
  have hcontE : ∀ i j, Continuous (fun y : V → ℝ ↦ p.hessian b r y i j) := fun i j =>
    hcontr.matrix_elem i j
  have hpsdr : ∀ y, (p.hessian b r y).PosSemidef := fun y => (hTr.2 b y).1
  have hbdr : ∀ i j y, |p.hessian b r y i j| ≤ (Fintype.card V : ℝ) := fun i j y =>
    (hTr.2 b y).2.2 i j
  have hpsdq : (p.hessian b q x).PosSemidef := (hTq.2 b x).1

  have hB : (Real.exp (-(p.variances.2.1 * (Fintype.card V : ℝ) * (r - q))) •
      p.hessian b q x).PosSemidef :=
    posSemidef_real_smul _ _ (Real.exp_pos _).le hpsdq
  have hAB := hlow r hr b x
  have hmono := hTrace V (conditionalHessian p b q r x)
    (Real.exp (-(p.variances.2.1 * (Fintype.card V : ℝ) * (r - q))) • p.hessian b q x) hB hAB

  set E := Real.exp (-(p.variances.2.1 * (Fintype.card V : ℝ) * (r - q))) with hEdef
  have hLHS : Matrix.trace ((E • p.hessian b q x) * (E • p.hessian b q x)) =
      E * E * Matrix.trace (p.hessian b q x * p.hessian b q x) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  have hEE : Real.exp (-(2 * (p.variances.2.1 * Fintype.card V) * (r - q))) = E * E := by
    rw [hEdef, ← Real.exp_add]
    congr 1
    ring

  have hA : conditionalHessian p b q r x =
      fun i j ↦ ∫ y, p.hessian b r y i j ∂(p.transitionLaw b q r x) := by
    funext i j
    exact hT _ ((hcontE i j).measurable) ⟨_, fun y => hbdr i j y⟩
  have hsqint : ∀ i j, Integrable (fun y ↦ (p.hessian b r y i j) ^ 2) (p.transitionLaw b q r x) :=
    fun i j => hint _ ((hcontE i j).pow 2).measurable
      ⟨(Fintype.card V : ℝ) ^ 2, fun y => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbdr i j y) 2⟩
  have hcontTr : Continuous (fun y : V → ℝ ↦ Matrix.trace (p.hessian b r y * p.hessian b r y)) :=
    (hcontr.matrix_mul hcontr).matrix_trace
  have hbdTr : ∃ C : ℝ, ∀ y, |Matrix.trace (p.hessian b r y * p.hessian b r y)| ≤ C :=
    ⟨_, fun y => abs_trace_mul_self_le _ _ (Nat.cast_nonneg _) (fun i j => hbdr i j y)⟩
  have hJ := hJensen (V → ℝ) V (p.transitionLaw b q r x) (fun y ↦ p.hessian b r y)
    (fun y => (hpsdr y).1)
    (fun i j => ⟨hint _ (hcontE i j).measurable ⟨_, fun y => hbdr i j y⟩, hsqint i j⟩)
  have hJc : Matrix.trace (conditionalHessian p b q r x * conditionalHessian p b q r x) ≤
      ∫ y, Matrix.trace (p.hessian b r y * p.hessian b r y) ∂(p.transitionLaw b q r x) := by
    rw [hA]
    exact hJ

  calc Real.exp (-(2 * (p.variances.2.1 * Fintype.card V) * (r - q))) *
        Matrix.trace (p.hessian b q x * p.hessian b q x)
      = E * E * Matrix.trace (p.hessian b q x * p.hessian b q x) := by rw [hEE]
    _ = Matrix.trace ((E • p.hessian b q x) * (E • p.hessian b q x)) := hLHS.symm
    _ ≤ Matrix.trace (conditionalHessian p b q r x * conditionalHessian p b q r x) := hmono
    _ ≤ ∫ y, Matrix.trace (p.hessian b r y * p.hessian b r y) ∂(p.transitionLaw b q r x) := hJc
    _ = p.transition b q r x (fun y ↦ Matrix.trace (p.hessian b r y * p.hessian b r y)) :=
          (hT _ (hcontTr.measurable) hbdTr).symm

end

end SpinGlass.W.GS034
