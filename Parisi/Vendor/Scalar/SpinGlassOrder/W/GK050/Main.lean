-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK050

open Set MeasureTheory
open SpinGlass SpinGlass.BP.GK

variable {V : Type} [Fintype V]

theorem indicator_mem_Icc (σ τ : Config V) :
    (if τ = σ then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
  split_ifs <;> norm_num

theorem finiteExponent_continuous_gk050 (σ : Config V) :
    Continuous fun z : (Bond V → ℝ) × (V → ℝ) ↦ finiteExponent (Sum.elim z.1 z.2) σ := by
  unfold finiteExponent fieldValue
  simp only [Sum.elim_inl, Sum.elim_inr]
  fun_prop

theorem finiteGibbsMean_continuous_gk050 (f : Config V → ℝ) :
    Continuous fun z : (Bond V → ℝ) × (V → ℝ) ↦ finiteGibbsMean (Sum.elim z.1 z.2) f := by
  unfold finiteGibbsMean finitePartition
  have hE := finiteExponent_continuous_gk050 (V := V)
  refine Continuous.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro z
    exact (finitePartition_pos _).ne'

theorem finiteGibbsMean_mem_Icc_gk050 (ω : Disorder V) (f : Config V → ℝ)
    (hf : ∀ σ, f σ ∈ Icc (0 : ℝ) 1) : finiteGibbsMean ω f ∈ Icc (0 : ℝ) 1 := by
  unfold finiteGibbsMean
  refine ⟨div_nonneg (Finset.sum_nonneg fun σ _ ↦
    mul_nonneg (Real.exp_pos _).le (hf σ).1) (finitePartition_pos ω).le, ?_⟩
  apply div_le_one_of_le₀ _ (finitePartition_pos ω).le
  unfold finitePartition
  exact Finset.sum_le_sum fun σ _ ↦ mul_le_of_le_one_right (Real.exp_pos _).le (hf σ).2

theorem gridContinuationMean_terminal_gk050 (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (f : Config V → ℝ) (L : List ℝ) (hL : ∀ q r rest, L ≠ q :: r :: rest) (x : V → ℝ) :
    gridContinuationMean bonds c ν f L x = finiteGibbsMean (Sum.elim bonds x) f := by
  match L, hL with
  | [], _ => rfl
  | [_], _ => rfl
  | q :: r :: rest, h => exact absurd rfl (h q r rest)

theorem terminal_good_gk050 (ν : OrderParameter) (f : Config V → ℝ)
    (hf : ∀ σ, f σ ∈ Icc (0 : ℝ) 1) (L : List ℝ) (hL : ∀ q r rest, L ≠ q :: r :: rest) :
    ContinuousOn (fun z : ℝ × Coefficients V ↦ gridContinuationMean z.2.1 z.1 ν f L z.2.2)
      (Ici 0 ×ˢ univ) ∧
      ∀ z ∈ Ici (0 : ℝ) ×ˢ (univ : Set (Coefficients V)),
        gridContinuationMean z.2.1 z.1 ν f L z.2.2 ∈ Icc (0 : ℝ) 1 := by
  have hc : Continuous fun z : ℝ × Coefficients V ↦ finiteGibbsMean (Sum.elim z.2.1 z.2.2) f :=
    (finiteGibbsMean_continuous_gk050 f).comp continuous_snd
  have heq : (fun z : ℝ × Coefficients V ↦ gridContinuationMean z.2.1 z.1 ν f L z.2.2) =
      fun z : ℝ × Coefficients V ↦ finiteGibbsMean (Sum.elim z.2.1 z.2.2) f := by
    funext z
    exact gridContinuationMean_terminal_gk050 _ _ _ f L hL _
  refine ⟨?_, fun z _ ↦ ?_⟩
  · rw [heq]
    exact hc.continuousOn
  · rw [gridContinuationMean_terminal_gk050 _ _ _ f L hL _]
    exact finiteGibbsMean_mem_Icc_gk050 _ f hf

theorem continuation_mean_good_gk050 (ν : OrderParameter)
    (hT : ∀ q r tail, ContinuousTiltedStep V ν q r tail)
    (hK : ∀ c q r tail, IsFieldKernel
      (fun bx : Coefficients V ↦ SpinGlass.BP.GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2))
    (f : Config V → ℝ) (hf : ∀ σ, f σ ∈ Icc (0 : ℝ) 1) (levels : List ℝ) :
    ContinuousOn (fun z : ℝ × Coefficients V ↦ gridContinuationMean z.2.1 z.1 ν f levels z.2.2)
      (Ici 0 ×ˢ univ) ∧
      ∀ z ∈ Ici (0 : ℝ) ×ˢ (univ : Set (Coefficients V)),
        gridContinuationMean z.2.1 z.1 ν f levels z.2.2 ∈ Icc (0 : ℝ) 1 := by
  induction levels with
  | nil => exact terminal_good_gk050 ν f hf [] (by simp)
  | cons q l ih =>
    cases l with
    | nil => exact terminal_good_gk050 ν f hf [q] (by simp)
    | cons r rest =>
      obtain ⟨hcont, hbound⟩ := ih

      have hF : ContinuousOn (fun p : (ℝ × Coefficients V) × (V → ℝ) ↦
          gridContinuationMean p.1.2.1 p.1.1 ν f (r :: rest) p.2) ((Ici (0 : ℝ) ×ˢ univ) ×ˢ univ) := by
        have hmap : Continuous fun p : (ℝ × Coefficients V) × (V → ℝ) ↦
            ((p.1.1, (p.1.2.1, p.2)) : ℝ × Coefficients V) := by fun_prop
        exact hcont.comp hmap.continuousOn fun p hp ↦ Set.mk_mem_prod hp.1.1 (Set.mem_univ _)
      have hFb : ∀ p ∈ (Ici (0 : ℝ) ×ˢ (univ : Set (Coefficients V))) ×ˢ (univ : Set (V → ℝ)),
          |gridContinuationMean p.1.2.1 p.1.1 ν f (r :: rest) p.2| ≤ 1 := by
        intro p hp
        have h := hbound (p.1.1, (p.1.2.1, p.2)) (Set.mk_mem_prod hp.1.1 (Set.mem_univ _))
        exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
      have hstep := hT q r rest _ hF ⟨1, hFb⟩
      refine ⟨hstep, ?_⟩
      intro z hz
      have hc : (0 : ℝ) ≤ z.1 := hz.1

      have hgc : Continuous fun y : V → ℝ ↦ gridContinuationMean z.2.1 z.1 ν f (r :: rest) y := by
        have hcy : Continuous fun y : V → ℝ ↦ ((z.1, (z.2.1, y)) : ℝ × Coefficients V) := by
          fun_prop
        have hon : ContinuousOn (fun y : V → ℝ ↦ gridContinuationMean z.2.1 z.1 ν f (r :: rest) y)
            univ :=
          hcont.comp hcy.continuousOn fun y _ ↦ Set.mk_mem_prod hc (Set.mem_univ _)
        exact continuousOn_univ.mp hon
      have hbd : ∀ y, gridContinuationMean z.2.1 z.1 ν f (r :: rest) y ∈ Icc (0 : ℝ) 1 :=
        fun y ↦ hbound (z.1, (z.2.1, y)) (Set.mk_mem_prod hc (Set.mem_univ _))
      have hgb : ∃ C : ℝ, ∀ y, |gridContinuationMean z.2.1 z.1 ν f (r :: rest) y| ≤ C :=
        ⟨1, fun y ↦ abs_le.mpr ⟨by linarith [(hbd y).1], (hbd y).2⟩⟩
      have hKz := (hK z.1 q r rest).2 (z.2.1, z.2.2)
      have := hKz.1
      have hint := hKz.2 _ hgc.measurable hgb
      show tiltedGridStep z.2.1 z.1 ν q r rest z.2.2
        (fun y ↦ gridContinuationMean z.2.1 z.1 ν f (r :: rest) y) ∈ Icc (0 : ℝ) 1
      have hval : tiltedGridStep z.2.1 z.1 ν q r rest z.2.2
          (fun y ↦ gridContinuationMean z.2.1 z.1 ν f (r :: rest) y) =
          ∫ y, gridContinuationMean z.2.1 z.1 ν f (r :: rest) y
            ∂(SpinGlass.BP.GRID0.tiltedStepLaw z.2.1 z.1 ν q r rest z.2.2) := hint.2
      rw [hval]
      refine ⟨integral_nonneg fun y ↦ (hbd y).1, ?_⟩
      calc ∫ y, gridContinuationMean z.2.1 z.1 ν f (r :: rest) y ∂_
          ≤ ∫ _y, (1 : ℝ) ∂_ := integral_mono hint.1 (integrable_const 1) fun y ↦ (hbd y).2
        _ = 1 := by simp

theorem main : SpinGlass.BP.GK.ContinuationProbabilityContinuity := by
  unfold ContinuationProbabilityContinuity ContinuousContinuationProbabilities
  intro V _ ν hT hK levels σ
  dsimp only
  exact continuation_mean_good_gk050 ν hT hK _ (fun τ ↦ indicator_mem_Icc σ τ) levels

end SpinGlass.W.GK050
