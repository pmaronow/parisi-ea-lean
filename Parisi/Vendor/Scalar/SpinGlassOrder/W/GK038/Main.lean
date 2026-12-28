-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK038

open MeasureTheory ProbabilityTheory SpinGlass SpinGlass.BP.GK
open scoped Classical

theorem measurable_kernel_integral {Θ E : Type} [MeasurableSpace Θ] [MeasurableSpace E]
    (κ : Θ → Measure E) (hκ : Measurable κ) (hprob : ∀ θ, IsProbabilityMeasure (κ θ))
    (H : Θ → E → ℝ) (hH : Measurable (fun p : Θ × E ↦ H p.1 p.2)) :
    Measurable (fun θ ↦ ∫ y, H θ y ∂κ θ) := by
  let K : Kernel Θ E := ⟨κ, hκ⟩
  have : IsMarkovKernel K := ⟨fun θ ↦ hprob θ⟩
  exact (hH.stronglyMeasurable.integral_kernel_prod_right (κ := K)).measurable

theorem kernel_integral_bounds {Θ Γ E : Type} [MeasurableSpace Θ] [MeasurableSpace Γ]
    [MeasurableSpace E] (K' : Γ → Measure E) (hK' : Measurable K')
    (hKp : ∀ γ, IsProbabilityMeasure (K' γ)) (φ : Θ → Γ) (hφ : Measurable φ)
    (F : Θ × E → ℝ) (hF : Measurable F) (C : ℝ) (hFb : ∀ t, |F t| ≤ C) :
    Measurable (fun θ ↦ ∫ y, F (θ, y) ∂K' (φ θ)) ∧ ∀ θ, |∫ y, F (θ, y) ∂K' (φ θ)| ≤ C := by
  have hKm : Measurable fun θ ↦ K' (φ θ) := hK'.comp hφ
  have hKp' : ∀ θ, IsProbabilityMeasure (K' (φ θ)) := fun θ ↦ hKp (φ θ)
  refine ⟨measurable_kernel_integral _ hKm hKp' (fun θ y ↦ F (θ, y)) hF, fun θ ↦ ?_⟩
  have := hKp' θ
  calc |∫ y, F (θ, y) ∂K' (φ θ)| = ‖∫ y, F (θ, y) ∂K' (φ θ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ C * (K' (φ θ)).real Set.univ :=
        norm_integral_le_of_norm_le_const (f := fun y ↦ F (θ, y)) (C := C)
          (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hFb (θ, y)))
    _ = C := by rw [probReal_univ, mul_one]

theorem abs_finiteGibbsMean_le {V : Type} [Fintype V] (ω : Disorder V) (f : Config V → ℝ)
    (C : ℝ) (hf : ∀ σ, |f σ| ≤ C) : |finiteGibbsMean ω f| ≤ C := by
  have hZ := finitePartition_pos ω
  unfold finiteGibbsMean
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |∑ σ, Real.exp (finiteExponent ω σ) * f σ|
      ≤ ∑ σ, |Real.exp (finiteExponent ω σ) * f σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, Real.exp (finiteExponent ω σ) * C := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hf σ) (Real.exp_pos _).le
    _ = C * finitePartition ω := by
        unfold finitePartition
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ mul_comm _ _

theorem measurable_finiteGibbsMean {Θ V : Type} [Fintype V] [MeasurableSpace Θ]
    (ω : Θ → Disorder V) (hω : Measurable ω) (f : Θ → Config V → ℝ)
    (hf : ∀ σ, Measurable fun θ ↦ f θ σ) :
    Measurable (fun θ ↦ finiteGibbsMean (ω θ) (f θ)) := by
  have hE : ∀ σ : Config V, Measurable fun θ ↦ Real.exp (finiteExponent (ω θ) σ) := by
    intro σ
    unfold finiteExponent fieldValue
    have hcoord : ∀ i : Bond V ⊕ V, Measurable fun θ ↦ ω θ i := fun i ↦
      (measurable_pi_apply i).comp hω
    refine Measurable.exp ?_
    refine Measurable.add ?_ ?_
    · exact Finset.measurable_sum _ fun e _ ↦
        ((hcoord (Sum.inl e)).mul measurable_const).mul measurable_const
    · exact Finset.measurable_sum _ fun x _ ↦
        ((hcoord (Sum.inr x)).mul measurable_const)
  have hnum : Measurable fun θ ↦ ∑ σ : Config V, Real.exp (finiteExponent (ω θ) σ) * f θ σ :=
    Finset.measurable_sum _ fun σ _ ↦ (hE σ).mul (hf σ)
  have hden : Measurable fun θ ↦ finitePartition (ω θ) :=
    Finset.measurable_sum _ fun σ _ ↦ hE σ
  unfold finiteGibbsMean
  exact hnum.div hden

theorem terminal_bound {Θ V : Type} [Fintype V] [MeasurableSpace Θ] (C : ℝ)
    (β : Θ → Bond V → ℝ) (ξ : Θ → V → ℝ) (hβ : Measurable β) (hξ : Measurable ξ)
    (G : Θ × Config V → ℝ) (hG : Measurable G) (hbd : ∀ y, |G y| ≤ C) :
    Measurable (fun θ ↦ finiteGibbsMean (Sum.elim (β θ) (ξ θ)) (fun σ ↦ G (θ, σ))) ∧
      ∀ θ, |finiteGibbsMean (Sum.elim (β θ) (ξ θ)) (fun σ ↦ G (θ, σ))| ≤ C := by
  have hω : Measurable fun θ ↦ Sum.elim (β θ) (ξ θ) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    cases i with
    | inl e => exact (measurable_pi_apply e).comp hβ
    | inr x => exact (measurable_pi_apply x).comp hξ
  refine ⟨?_, fun θ ↦ abs_finiteGibbsMean_le _ _ C fun σ ↦ hbd (θ, σ)⟩
  exact measurable_finiteGibbsMean _ hω _ fun σ ↦ hG.comp (measurable_id.prodMk measurable_const)

theorem measurable_finCons {V : Type} {n : ℕ} :
    Measurable fun p : (V → ℝ) × (Fin n → V → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → V → ℝ) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  induction i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_fst
  | succ j => simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd

theorem recordedPathMean_bounds {V : Type} [Fintype V] (c : ℝ) (ν : OrderParameter)
    (hK : ∀ q r tail, IsFieldKernel
      (fun bx : Coefficients V ↦ SpinGlass.BP.GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2)) (C : ℝ) :
    ∀ levels : List ℝ, ∀ (Θ : Type) [MeasurableSpace Θ] (β : Θ → Bond V → ℝ) (ξ : Θ → V → ℝ),
      Measurable β → Measurable ξ →
      ∀ g : Θ × (Fin levels.length → V → ℝ) × Config V → ℝ, Measurable g → (∀ y, |g y| ≤ C) →
        Measurable (fun θ ↦ recordedPathMean (β θ) c ν levels (fun xs σ ↦ g (θ, xs, σ)) (ξ θ)) ∧
          ∀ θ, |recordedPathMean (β θ) c ν levels (fun xs σ ↦ g (θ, xs, σ)) (ξ θ)| ≤ C := by
  intro levels
  induction levels with
  | nil =>
    intro Θ _ β ξ hβ hξ g hg hC
    have hG : Measurable fun t : Θ × Config V ↦
        g (t.1, (fun j : Fin 0 ↦ (j.elim0 : V → ℝ)), t.2) :=
      hg.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact terminal_bound C β ξ hβ hξ _ hG fun y ↦ hC _
  | cons q rest ih =>
    cases rest with
    | nil =>
      intro Θ _ β ξ hβ hξ g hg hC
      have hG : Measurable fun t : Θ × Config V ↦
          g (t.1, (fun _ : Fin 1 ↦ ξ t.1), t.2) :=
        hg.comp (measurable_fst.prodMk ((measurable_pi_iff.mpr fun _ ↦
          hξ.comp measurable_fst).comp measurable_id |>.prodMk measurable_snd))
      exact terminal_bound C β ξ hβ hξ _ hG fun y ↦ hC _
    | cons r tail =>
      intro Θ _ β ξ hβ hξ g hg hC

      let g' : (Θ × (V → ℝ)) × (Fin (r :: tail).length → V → ℝ) × Config V → ℝ :=
        fun t ↦ g (t.1.1, Fin.cons (ξ t.1.1) t.2.1, t.2.2)
      have hg' : Measurable g' :=
        hg.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_finCons (V := V) (n := (r :: tail).length)).comp
            ((hξ.comp (measurable_fst.comp measurable_fst)).prodMk
              (measurable_fst.comp measurable_snd)) |>.prodMk
            (measurable_snd.comp measurable_snd)))
      have hgC : ∀ y, |g' y| ≤ C := fun y ↦ hC _
      obtain ⟨hFm, hFb⟩ := ih (Θ × (V → ℝ)) (fun t ↦ β t.1) (fun t ↦ t.2)
        (hβ.comp measurable_fst) measurable_snd g' hg' hgC

      obtain ⟨F, hFdef⟩ : ∃ F : Θ × (V → ℝ) → ℝ, F = fun t ↦
          recordedPathMean (β t.1) c ν (r :: tail) (fun xs σ ↦ g (t.1, Fin.cons (ξ t.1) xs, σ)) t.2 :=
        ⟨_, rfl⟩
      have hFm' : Measurable F := hFdef ▸ hFm
      have hFb' : ∀ t, |F t| ≤ C := fun t ↦ hFdef ▸ hFb t
      have hK1 : Measurable (fun bx : Coefficients V ↦
          SpinGlass.BP.GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2) := (hK q r tail).1
      have hK1p : ∀ bx : Coefficients V, IsProbabilityMeasure
          (SpinGlass.BP.GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2) :=
        fun bx ↦ ((hK q r tail).2 bx).1
      have hpair : Measurable fun θ ↦ ((β θ, ξ θ) : Coefficients V) := hβ.prodMk hξ
      have key : ∀ θ, recordedPathMean (β θ) c ν (q :: r :: tail) (fun xs σ ↦ g (θ, xs, σ)) (ξ θ)
          = ∫ y, F (θ, y) ∂SpinGlass.BP.GRID0.tiltedStepLaw (β θ) c ν q r tail (ξ θ) := by
        intro θ
        have hF_θ : Measurable fun y ↦ F (θ, y) := hFm'.comp (measurable_const.prodMk measurable_id)
        have hI := ((hK q r tail).2 (β θ, ξ θ)).2 (fun y ↦ F (θ, y)) hF_θ ⟨C, fun y ↦ hFb' (θ, y)⟩
        have hFθ : (fun y ↦ recordedPathMean (β θ) c ν (r :: tail)
            (fun fields σ ↦ g (θ, Fin.cons (ξ θ) fields, σ)) y) = fun y ↦ F (θ, y) := by
          funext y; rw [hFdef]
        rw [recordedPathMean, hFθ]
        exact hI.2
      obtain ⟨hint, hbd⟩ := kernel_integral_bounds
        (fun bx : Coefficients V ↦ SpinGlass.BP.GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
        hK1 hK1p (fun θ ↦ (β θ, ξ θ)) hpair F hFm' C hFb'
      refine ⟨?_, fun θ ↦ ?_⟩
      · simp only [key]; exact hint
      · rw [key θ]; exact hbd θ

theorem main : SpinGlass.BP.GK.RecordedPathBounds := by
  intro V _ c ν hK levels f hf C hC
  dsimp only
  have hg : Measurable fun t : Coefficients V × (Fin levels.length → V → ℝ) × Config V ↦
      f (t.1.1, t.2.1, t.2.2) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
  exact recordedPathMean_bounds c ν hK C levels (Coefficients V) (fun bx ↦ bx.1) (fun bx ↦ bx.2)
    measurable_fst measurable_snd _ hg (fun y ↦ hC _)

end SpinGlass.W.GK038
