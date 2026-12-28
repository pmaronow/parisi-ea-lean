-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK009

open Filter Set SpinGlass.BP SpinGlass.BP.GK
open scoped ContDiff Classical

noncomputable section

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype V]

omit [Fintype V] in

theorem uniqueDiffOn_prod_univ {s : Set E} (hconv : Convex ℝ s) (hint : (interior s).Nonempty) :
    UniqueDiffOn ℝ (s ×ˢ (univ : Set (V → ℝ))) := by
  refine uniqueDiffOn_convex (hconv.prod convex_univ) ?_
  rw [interior_prod_eq, interior_univ]
  exact hint.prod univ_nonempty

theorem le_exp_rate_mono {x C C' t : ℝ} (hx : x ≤ C * Real.exp (C * t)) (hC : 0 ≤ C)
    (hCC : C ≤ C') (ht : 0 ≤ t) : x ≤ C' * Real.exp (C' * t) :=
  hx.trans (mul_le_mul hCC (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCC ht))
    (Real.exp_nonneg _) (hC.trans hCC))

theorem exponentialJetsOn_congr {s : Set E} {f g : E × (V → ℝ) → ℝ}
    (hf : ExponentialJetsOn s f) (hfg : EqOn g f (s ×ˢ univ)) : ExponentialJetsOn s g := by
  refine ⟨hf.1.congr (fun z hz => hfg hz), fun n => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2 n
  exact ⟨C, hC0, fun z hz => by rw [iteratedFDerivWithin_congr hfg hz n]; exact hC z hz⟩

theorem exponentialJetsOn_sum {ι : Type} [Fintype ι] {s : Set E}
    (f : ι → E × (V → ℝ) → ℝ) (hU : UniqueDiffOn ℝ (s ×ˢ (univ : Set (V → ℝ))))
    (hf : ∀ i, ExponentialJetsOn s (f i)) :
    ExponentialJetsOn s (fun z ↦ ∑ i, f i z) := by
  refine ⟨ContDiffOn.sum (fun i _ => (hf i).1), fun n => ?_⟩
  choose C hC0 hC using fun i => (hf i).2 n
  set M : ℝ := ∑ i, C i with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => hC0 i
  have hCM : ∀ i, C i ≤ M := fun i => Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i)
  have hD0 : 0 ≤ ((Fintype.card ι : ℝ) + 1) * M := mul_nonneg (by positivity) hM0
  have hMD : M ≤ ((Fintype.card ι : ℝ) + 1) * M := by nlinarith
  have hcardD : (Fintype.card ι : ℝ) * M ≤ ((Fintype.card ι : ℝ) + 1) * M := by nlinarith
  refine ⟨((Fintype.card ι : ℝ) + 1) * M, hD0, fun z hz => ?_⟩
  have hfun : (fun z ↦ ∑ i, f i z) = ∑ i, f i := by
    funext z
    simp [Finset.sum_apply]
  have hterm : ∀ i, ‖iteratedFDerivWithin ℝ n (f i) (s ×ˢ univ) z‖ ≤
      M * Real.exp (M * ‖z.2‖) := fun i =>
    le_exp_rate_mono (hC i z hz) (hC0 i) (hCM i) (norm_nonneg _)
  rw [hfun, iteratedFDerivWithin_sum_apply hU hz
    (fun j _ => ((hf j).1 z hz).of_le (by exact_mod_cast le_top))]
  calc ‖∑ i, iteratedFDerivWithin ℝ n (f i) (s ×ˢ univ) z‖
      ≤ ∑ i, ‖iteratedFDerivWithin ℝ n (f i) (s ×ˢ univ) z‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, M * Real.exp (M * ‖z.2‖) := Finset.sum_le_sum fun i _ => hterm i
    _ = (Fintype.card ι : ℝ) * M * Real.exp (M * ‖z.2‖) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ((Fintype.card ι : ℝ) + 1) * M * Real.exp (((Fintype.card ι : ℝ) + 1) * M * ‖z.2‖) :=
        mul_le_mul hcardD (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hMD (norm_nonneg _)))
          (Real.exp_nonneg _) hD0

theorem contDiffOn_fderivWithin_apply {G : E × (V → ℝ) → ℝ} {S : Set (E × (V → ℝ))}
    (hG : ContDiffOn ℝ ∞ G S) (hU : UniqueDiffOn ℝ S) (w : E × (V → ℝ)) :
    ContDiffOn ℝ ∞ (fun z ↦ fderivWithin ℝ G S z w) S :=
  (hG.fderivWithin hU (by simp)).clm_apply contDiffOn_const

theorem exponentialJetsOn_fderivWithin_apply {s : Set E} {G : E × (V → ℝ) → ℝ}
    (hG : ExponentialJetsOn s G) (hU : UniqueDiffOn ℝ (s ×ˢ (univ : Set (V → ℝ))))
    (w : E × (V → ℝ)) :
    ExponentialJetsOn s (fun z ↦ fderivWithin ℝ G (s ×ˢ univ) z w) := by
  refine ⟨contDiffOn_fderivWithin_apply hG.1 hU w, fun n => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hG.2 (n + 1)
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ G (s ×ˢ univ)) (s ×ˢ univ) :=
    hG.1.fderivWithin hU (by simp)
  have ha0 : 0 ≤ ‖ContinuousLinearMap.apply ℝ ℝ w‖ := norm_nonneg (ContinuousLinearMap.apply ℝ ℝ w)
  refine ⟨(‖ContinuousLinearMap.apply ℝ ℝ w‖ + 1) * C, mul_nonneg (by positivity) hC0,
    fun z hz => ?_⟩
  have hfun : (fun z ↦ fderivWithin ℝ G (s ×ˢ univ) z w) =
      ContinuousLinearMap.apply ℝ ℝ w ∘ fderivWithin ℝ G (s ×ˢ univ) := rfl
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ w).iteratedFDerivWithin_comp_left
    (hD z hz) hU hz (i := n) (by exact_mod_cast le_top)
  have hnorm := ContinuousLinearMap.norm_compContinuousMultilinearMap_le
    (ContinuousLinearMap.apply ℝ ℝ w) (iteratedFDerivWithin ℝ n (fderivWithin ℝ G (s ×ˢ univ))
      (s ×ˢ univ) z)
  rw [norm_iteratedFDerivWithin_fderivWithin hU hz] at hnorm
  rw [hfun, hcomp]
  have hx : ‖iteratedFDerivWithin ℝ (n + 1) G (s ×ˢ univ) z‖ ≤ C * Real.exp (C * ‖z.2‖) :=
    hC z hz
  have hbound : ‖ContinuousLinearMap.apply ℝ ℝ w‖ * (C * Real.exp (C * ‖z.2‖)) ≤
      ((‖ContinuousLinearMap.apply ℝ ℝ w‖ + 1) * C) *
        Real.exp (((‖ContinuousLinearMap.apply ℝ ℝ w‖ + 1) * C) * ‖z.2‖) := by
    have h1 : ‖ContinuousLinearMap.apply ℝ ℝ w‖ * C ≤ (‖ContinuousLinearMap.apply ℝ ℝ w‖ + 1) * C := by
      nlinarith
    have h2 : Real.exp (C * ‖z.2‖) ≤
        Real.exp (((‖ContinuousLinearMap.apply ℝ ℝ w‖ + 1) * C) * ‖z.2‖) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
    calc ‖ContinuousLinearMap.apply ℝ ℝ w‖ * (C * Real.exp (C * ‖z.2‖))
        = (‖ContinuousLinearMap.apply ℝ ℝ w‖ * C) * Real.exp (C * ‖z.2‖) := by ring
      _ ≤ ((‖ContinuousLinearMap.apply ℝ ℝ w‖ + 1) * C) *
          Real.exp (((‖ContinuousLinearMap.apply ℝ ℝ w‖ + 1) * C) * ‖z.2‖) :=
        mul_le_mul h1 h2 (Real.exp_nonneg _) (mul_nonneg (by positivity) hC0)
  calc ‖(ContinuousLinearMap.apply ℝ ℝ w).compContinuousMultilinearMap
        (iteratedFDerivWithin ℝ n (fderivWithin ℝ G (s ×ˢ univ)) (s ×ˢ univ) z)‖
      ≤ ‖ContinuousLinearMap.apply ℝ ℝ w‖ * ‖iteratedFDerivWithin ℝ (n + 1) G (s ×ˢ univ) z‖ := hnorm
    _ ≤ ‖ContinuousLinearMap.apply ℝ ℝ w‖ * (C * Real.exp (C * ‖z.2‖)) :=
        mul_le_mul_of_nonneg_left hx ha0
    _ ≤ _ := hbound

theorem coordinatePartial_slice {s : Set E} (G : E × (V → ℝ) → ℝ) {a : E} (ha : a ∈ s)
    (y : V → ℝ) (i : V) (hG : DifferentiableWithinAt ℝ G (s ×ˢ univ) (a, y)) :
    SpinGlass.BP.GRID0.coordinatePartial (fun w ↦ G (a, w)) y i =
      fderivWithin ℝ G (s ×ˢ univ) (a, y) (0, Pi.single i (1 : ℝ)) := by
  have hγ : HasDerivAt (fun t : ℝ ↦ ((a, Function.update y i t) : E × (V → ℝ)))
      (0, Pi.single i (1 : ℝ)) (y i) :=
    (hasDerivAt_const (y i) a).prodMk (hasDerivAt_update y i (y i))
  have hG2 : HasFDerivWithinAt G (fderivWithin ℝ G (s ×ˢ univ) (a, y)) (s ×ˢ univ)
      (a, Function.update y i (y i)) := by
    rw [Function.update_eq_self]
    exact hG.hasFDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ ↦ ((a, Function.update y i t) : E × (V → ℝ))) univ
      (s ×ˢ univ) := fun t _ => ⟨ha, mem_univ _⟩
  have hcomp := hG2.comp_hasDerivWithinAt (y i) hγ.hasDerivWithinAt hmaps
  exact (hasDerivWithinAt_univ.1 hcomp).deriv

theorem heatFieldLaplacian_eq_sum {s : Set E} {F : E × (V → ℝ) → ℝ}
    (hF : ContDiffOn ℝ ∞ F (s ×ˢ univ)) (hU : UniqueDiffOn ℝ (s ×ˢ (univ : Set (V → ℝ))))
    {a : E} (ha : a ∈ s) (b : V → ℝ) :
    heatFieldLaplacian F (a, b) =
      ∑ i : V, fderivWithin ℝ (fun y ↦ fderivWithin ℝ F (s ×ˢ univ) y (0, Pi.single i (1 : ℝ)))
        (s ×ˢ univ) (a, b) (0, Pi.single i (1 : ℝ)) := by
  have hdiff : ∀ y : V → ℝ, DifferentiableWithinAt ℝ F (s ×ˢ univ) (a, y) := fun y =>
    hF.differentiableOn (by simp) _ ⟨ha, mem_univ _⟩
  have hΦ : ∀ i : V, DifferentiableWithinAt ℝ
      (fun y ↦ fderivWithin ℝ F (s ×ˢ univ) y (0, Pi.single i (1 : ℝ))) (s ×ˢ univ) (a, b) :=
    fun i => (contDiffOn_fderivWithin_apply hF hU _).differentiableOn (by simp) _
      ⟨ha, mem_univ _⟩
  have key : ∀ i : V,
      SpinGlass.BP.GRID0.coordinatePartial
        (fun y ↦ SpinGlass.BP.GRID0.coordinatePartial (fun w ↦ F (a, w)) y i) b i =
      fderivWithin ℝ (fun y ↦ fderivWithin ℝ F (s ×ˢ univ) y (0, Pi.single i (1 : ℝ)))
        (s ×ˢ univ) (a, b) (0, Pi.single i (1 : ℝ)) := by
    intro i
    have hfun : (fun y ↦ SpinGlass.BP.GRID0.coordinatePartial (fun w ↦ F (a, w)) y i) =
        fun y ↦ fderivWithin ℝ F (s ×ˢ univ) (a, y) (0, Pi.single i (1 : ℝ)) :=
      funext fun y => coordinatePartial_slice F ha y i (hdiff y)
    rw [hfun]
    exact coordinatePartial_slice
      (fun z ↦ fderivWithin ℝ F (s ×ˢ univ) z (0, Pi.single i (1 : ℝ))) ha b i (hΦ i)
  unfold heatFieldLaplacian SpinGlass.BP.GRID0.fieldLaplacian SpinGlass.BP.GRID0.fieldHessian
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.sum_congr rfl fun i _ => key i

theorem main : SpinGlass.BP.GK.FieldJetClosure := by
  intro V E _ _ _ s hconv hint F hF
  have hU : UniqueDiffOn ℝ (s ×ˢ (univ : Set (V → ℝ))) := uniqueDiffOn_prod_univ hconv hint
  refine ⟨fun v => exponentialJetsOn_fderivWithin_apply hF hU (v, 0), ?_⟩
  have hΦ : ∀ i : V, ExponentialJetsOn s
      (fun y ↦ fderivWithin ℝ F (s ×ˢ univ) y (0, Pi.single i (1 : ℝ))) :=
    fun i => exponentialJetsOn_fderivWithin_apply hF hU _
  have hΨ : ∀ i : V, ExponentialJetsOn s
      (fun z ↦ fderivWithin ℝ (fun y ↦ fderivWithin ℝ F (s ×ˢ univ) y (0, Pi.single i (1 : ℝ)))
        (s ×ˢ univ) z (0, Pi.single i (1 : ℝ))) :=
    fun i => exponentialJetsOn_fderivWithin_apply (hΦ i) hU _
  refine exponentialJetsOn_congr
    (exponentialJetsOn_sum
      (fun i z ↦ fderivWithin ℝ (fun y ↦ fderivWithin ℝ F (s ×ˢ univ) y (0, Pi.single i (1 : ℝ)))
        (s ×ˢ univ) z (0, Pi.single i (1 : ℝ))) hU hΨ) ?_
  rintro ⟨a, b⟩ ⟨ha, -⟩
  exact heatFieldLaplacian_eq_sum hF.1 hU ha b

end

end SpinGlass.W.GK009
