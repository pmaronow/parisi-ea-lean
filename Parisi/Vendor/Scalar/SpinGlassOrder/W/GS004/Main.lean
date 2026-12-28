-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS004

open MeasureTheory ProbabilityTheory Set
open SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.GS
open scoped BigOperators Classical ENNReal

noncomputable section

theorem main : SpinGlass.BP.GS.BoundedTransitionTest := by
  intro hK V _ p hp q hq r hr f hf C hC
  have hT := (hK.2.2 V p hp).1 q hq r hr
  let κ : Kernel ((Bond V → ℝ) × (V → ℝ)) (V → ℝ) :=
    ⟨fun bx ↦ p.transitionLaw bx.1 q r bx.2, hT.1⟩
  have hmarkov : IsMarkovKernel κ := ⟨fun bx ↦ (hT.2 bx.1 bx.2).1⟩
  have hrep : ∀ z : (Bond V → ℝ) × (V → ℝ),
      p.transition z.1 q r z.2 (fun y ↦ f (z.1, y)) = ∫ y, f (z.1, y) ∂κ z := by
    intro z
    have hcomp : Measurable (fun y : V → ℝ ↦ f (z.1, y)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    exact ((hT.2 z.1 z.2).2 _ hcomp ⟨C, fun y ↦ hC (z.1, y)⟩).2
  have hjoint : StronglyMeasurable
      (Function.uncurry fun (z : (Bond V → ℝ) × (V → ℝ)) (y : V → ℝ) ↦ f (z.1, y)) := by
    have hm : Measurable (fun w : ((Bond V → ℝ) × (V → ℝ)) × (V → ℝ) ↦ f (w.1.1, w.2)) :=
      hf.comp (((measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    exact hm.stronglyMeasurable
  have hF : (fun z : (Bond V → ℝ) × (V → ℝ) ↦ p.transition z.1 q r z.2 (fun y ↦ f (z.1, y))) =
      fun z ↦ ∫ y, f (z.1, y) ∂κ z :=
    funext hrep
  have hmeas : Measurable (fun z : (Bond V → ℝ) × (V → ℝ) ↦ ∫ y, f (z.1, y) ∂κ z) :=
    (StronglyMeasurable.integral_kernel_prod_right hjoint).measurable
  have hbound : ∀ z : (Bond V → ℝ) × (V → ℝ),
      |p.transition z.1 q r z.2 (fun y ↦ f (z.1, y))| ≤ C := by
    intro z
    rw [hrep z, ← Real.norm_eq_abs]
    have hnorm := norm_integral_le_of_norm_le_const (μ := κ z) (C := C)
      (f := fun y ↦ f (z.1, y)) (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact hC (z.1, y))
    simpa using hnorm
  show Measurable (fun z : (Bond V → ℝ) × (V → ℝ) ↦ p.transition z.1 q r z.2 (fun y ↦ f (z.1, y))) ∧
    ∀ z : (Bond V → ℝ) × (V → ℝ), |p.transition z.1 q r z.2 (fun y ↦ f (z.1, y))| ≤ C
  exact ⟨by rw [hF]; exact hmeas, hbound⟩

end

end SpinGlass.W.GS004
