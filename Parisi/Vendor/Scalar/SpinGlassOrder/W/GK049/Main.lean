-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

namespace SpinGlass.W.GK049

open Filter MeasureTheory ProbabilityTheory Set
open SpinGlass SpinGlass.BP.GK

noncomputable section

private theorem history_mean_aux (V : Type) [Fintype V] (ν : OrderParameter)
    (H : ∀ q r tail, ContinuousTiltedStep V ν q r tail)
    (K : ∀ (c q r : ℝ) (tail : List ℝ), IsFieldKernel
      (fun bx : Coefficients V ↦ SpinGlass.BP.GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2))
    (tail : List ℝ) (f : ℝ × Coefficients V → ℝ)
    (hf : ContinuousOn f (Ici 0 ×ˢ (univ : Set (Coefficients V)))) (M : ℝ)
    (hM : ∀ z ∈ Ici (0 : ℝ) ×ˢ (univ : Set (Coefficients V)), |f z| ≤ M) :
    ∀ L : List ℝ,
      ContinuousOn (fun z : ℝ × Coefficients V ↦
          gridHistoryMean z.2.1 z.1 ν tail (fun y ↦ f (z.1, z.2.1, y)) L z.2.2)
        (Ici 0 ×ˢ (univ : Set (Coefficients V))) ∧
      ∀ z ∈ Ici (0 : ℝ) ×ˢ (univ : Set (Coefficients V)),
        |gridHistoryMean z.2.1 z.1 ν tail (fun y ↦ f (z.1, z.2.1, y)) L z.2.2| ≤ M := by
  intro L
  induction L with
  | nil =>
    refine ⟨?_, ?_⟩
    · have e : (fun z : ℝ × Coefficients V ↦
          gridHistoryMean z.2.1 z.1 ν tail (fun y ↦ f (z.1, z.2.1, y)) [] z.2.2) = fun z ↦ f z :=
        rfl
      rw [e]
      exact hf
    · intro z hz
      exact hM z hz
  | cons q rest ih =>
    cases rest with
    | nil =>
      refine ⟨?_, ?_⟩
      · have e : (fun z : ℝ × Coefficients V ↦
            gridHistoryMean z.2.1 z.1 ν tail (fun y ↦ f (z.1, z.2.1, y)) [q] z.2.2) =
            fun z ↦ f z := rfl
        rw [e]
        exact hf
      · intro z hz
        exact hM z hz
    | cons r earlier =>
      obtain ⟨ihC, ihB⟩ := ih

      have hφmaps : MapsTo (fun w : (ℝ × Coefficients V) × (V → ℝ) ↦ (w.1.1, (w.1.2.1, w.2)))
          ((Ici (0 : ℝ) ×ˢ (univ : Set (Coefficients V))) ×ˢ (univ : Set (V → ℝ))) (Ici (0 : ℝ) ×ˢ (univ : Set (Coefficients V))) := by
        intro w hw
        exact ⟨hw.1.1, trivial⟩
      have hFcont : ContinuousOn (fun w : (ℝ × Coefficients V) × (V → ℝ) ↦
          gridHistoryMean w.1.2.1 w.1.1 ν tail (fun y ↦ f (w.1.1, w.1.2.1, y)) (r :: earlier) w.2)
          ((Ici (0 : ℝ) ×ˢ (univ : Set (Coefficients V))) ×ˢ (univ : Set (V → ℝ))) := by
        have hc : ContinuousOn (fun w : (ℝ × Coefficients V) × (V → ℝ) ↦
            (w.1.1, (w.1.2.1, w.2))) ((Ici (0 : ℝ) ×ˢ (univ : Set (Coefficients V))) ×ˢ (univ : Set (V → ℝ))) := by
          fun_prop
        have h := ihC.comp hc hφmaps
        refine h.congr ?_
        intro w _
        rfl
      have hFbdd : ∀ w : (ℝ × Coefficients V) × (V → ℝ), w ∈ (Ici (0 : ℝ) ×ˢ (univ : Set (Coefficients V))) ×ˢ (univ : Set (V → ℝ)) →
          |gridHistoryMean w.1.2.1 w.1.1 ν tail (fun y ↦ f (w.1.1, w.1.2.1, y)) (r :: earlier) w.2|
            ≤ M := by
        intro w hw
        exact ihB (w.1.1, (w.1.2.1, w.2)) (hφmaps hw)

      have hstepC := H q r (earlier ++ tail) _ hFcont ⟨M, hFbdd⟩

      have hstepB : ∀ z : ℝ × Coefficients V, z ∈ Ici (0 : ℝ) ×ˢ (univ : Set (Coefficients V)) →
          |tiltedGridStep z.2.1 z.1 ν q r (earlier ++ tail) z.2.2 (fun y ↦
            gridHistoryMean z.2.1 z.1 ν tail (fun y' ↦ f (z.1, z.2.1, y')) (r :: earlier) y)| ≤ M := by
        intro z hz
        have hc : (0 : ℝ) ≤ z.1 := hz.1
        have hcont : Continuous (fun y : V → ℝ ↦
            gridHistoryMean z.2.1 z.1 ν tail (fun y' ↦ f (z.1, z.2.1, y')) (r :: earlier) y) :=
          ihC.comp_continuous (f := fun y : V → ℝ ↦ (z.1, (z.2.1, y)))
            (by fun_prop) (fun y ↦ ⟨hc, trivial⟩)
        have hb : ∀ y : V → ℝ,
            |gridHistoryMean z.2.1 z.1 ν tail (fun y' ↦ f (z.1, z.2.1, y')) (r :: earlier) y| ≤ M :=
          fun y ↦ ihB (z.1, (z.2.1, y)) ⟨hc, trivial⟩
        obtain ⟨hprob, hrep⟩ := (K z.1 q r (earlier ++ tail)).2 (z.2.1, z.2.2)
        obtain ⟨_, heq⟩ := hrep _ hcont.measurable ⟨M, hb⟩
        dsimp only at heq
        rw [heq]
        have hae : ∀ᵐ y ∂(SpinGlass.BP.GRID0.tiltedStepLaw z.2.1 z.1 ν q r (earlier ++ tail) z.2.2),
            ‖gridHistoryMean z.2.1 z.1 ν tail (fun y' ↦ f (z.1, z.2.1, y')) (r :: earlier) y‖ ≤ M :=
          ae_of_all _ (fun y ↦ by rw [Real.norm_eq_abs]; exact hb y)
        have hint := norm_integral_le_of_norm_le_const hae
        rw [probReal_univ, mul_one, Real.norm_eq_abs] at hint
        exact hint
      have hunf : (fun z : ℝ × Coefficients V ↦
            gridHistoryMean z.2.1 z.1 ν tail (fun y ↦ f (z.1, z.2.1, y)) (q :: r :: earlier) z.2.2) =
          fun z ↦ tiltedGridStep z.2.1 z.1 ν q r (earlier ++ tail) z.2.2 (fun y ↦
            gridHistoryMean z.2.1 z.1 ν tail (fun y' ↦ f (z.1, z.2.1, y')) (r :: earlier) y) :=
        rfl
      refine ⟨?_, ?_⟩
      · rw [hunf]
        exact hstepC
      · intro z hz
        exact hstepB z hz

end

theorem main : SpinGlass.BP.GK.HistoryVarianceContinuity := by
  intro V _ ν H K tail levels f hf M hM
  exact history_mean_aux V ν H K tail f hf M hM levels

end SpinGlass.W.GK049
