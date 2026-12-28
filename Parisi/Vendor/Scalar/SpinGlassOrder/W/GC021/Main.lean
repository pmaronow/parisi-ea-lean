-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC021

open MeasureTheory Set
open SpinGlass.BP.GRID0 SpinGlass.BP.GC
open scoped Classical

theorem abs_finiteGibbsMean_le {V : Type} [Fintype V] (ω : Disorder V) (f : Config V → ℝ)
    (B : ℝ) (hf : ∀ σ, |f σ| ≤ B) : |finiteGibbsMean ω f| ≤ B := by
  unfold finiteGibbsMean
  have hZ : 0 < finitePartition ω := finitePartition_pos ω
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |∑ σ : Config V, Real.exp (finiteExponent ω σ) * f σ|
      ≤ ∑ σ : Config V, |Real.exp (finiteExponent ω σ) * f σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Config V, Real.exp (finiteExponent ω σ) * B := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hf σ) (Real.exp_nonneg _)
    _ = B * finitePartition ω := by
        unfold finitePartition
        rw [← Finset.sum_mul, mul_comm]

theorem measurable_finiteGibbsMean_test {V : Type} [Fintype V] (f : Config V → ℝ) :
    Measurable (fun ω : Disorder V ↦ finiteGibbsMean ω f) := by
  simp only [finiteGibbsMean, finitePartition, finiteExponent, fieldValue]
  fun_prop

theorem measurable_sumElim_bonds {V : Type} (b : Bond V → ℝ) :
    Measurable (fun y : V → ℝ ↦ (Sum.elim b y : Bond V ⊕ V → ℝ)) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  rcases k with e | v
  · simp only [Sum.elim_inl]
    exact measurable_const
  · simp only [Sum.elim_inr]
    exact measurable_pi_apply v

theorem main : SpinGlass.BP.GC.CovarianceIncrement := by
  intro hk hKA hCTT V _ p hp hS hmag q hq b x r hr i j
  dsimp only
  intro hh
  have hr0 : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq.1 hr.1, hr.2⟩
  have h1r : (1 : ℝ) ∈ Icc r 1 := ⟨hr.2, le_rfl⟩

  have hKer := hk
  unfold GridKernel at hKer
  obtain ⟨-, -, hKer⟩ := hKer
  obtain ⟨hA, -, -, -, -, -, -, hMagB, hCont, -⟩ := hKer V p hp

  have hTr : ∀ f : (V → ℝ) → ℝ, Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      Integrable f (p.transitionLaw b q r x) ∧
        p.transition b q r x f = ∫ y, f y ∂(p.transitionLaw b q r x) := by
    intro f hf hb
    exact ((hA q hq r hr).2 b x).2 f hf hb

  have hu_meas : Measurable (fun y : V → ℝ ↦ p.covariance b r y i j) :=
    (hS.measurable r hr0 i j).comp (measurable_const.prodMk measurable_id)
  have hu_bdd : ∀ y : V → ℝ, |p.covariance b r y i j| ≤ 2 := fun y ↦ hS.bounded r hr0 b y i j

  have hΦ : Continuous (fun y : V → ℝ ↦ p.magnetization b r y) := by
    have hc := hCont.comp_continuous
      (f := fun y : V → ℝ ↦ ((r, (b, y)) : ℝ × ((Bond V → ℝ) × (V → ℝ))))
      (by fun_prop) (fun y ↦ ⟨hr0, mem_univ _⟩)
    exact hc.snd.fst
  have hmi : Measurable (fun y : V → ℝ ↦ p.magnetization b r y i) :=
    ((continuous_apply i).comp hΦ).measurable
  have hmj : Measurable (fun y : V → ℝ ↦ p.magnetization b r y j) :=
    ((continuous_apply j).comp hΦ).measurable
  have hw_meas : Measurable (fun y : V → ℝ ↦ p.magnetization b r y i * p.magnetization b r y j) :=
    hmi.mul hmj
  have hw_bdd : ∀ y : V → ℝ, |p.magnetization b r y i * p.magnetization b r y j| ≤ 1 := by
    intro y
    have h1 := hMagB r hr0 b y i
    have h2 := hMagB r hr0 b y j
    rw [abs_mul]
    nlinarith [abs_nonneg (p.magnetization b r y i), abs_nonneg (p.magnetization b r y j)]

  have hspin : ∀ σ : Config V, |spin σ i * spin σ j| ≤ 1 := by
    intro σ
    unfold spin
    split_ifs <;> norm_num

  have tower : p.continuation b q x (fun σ ↦ spin σ i * spin σ j) =
      p.transition b q r x (fun y ↦ p.continuation b r y (fun σ ↦ spin σ i * spin σ j)) := by
    have hG : Measurable (fun y : V → ℝ ↦
        finiteGibbsMean (Sum.elim b y) (fun σ ↦ spin σ i * spin σ j)) :=
      (measurable_finiteGibbsMean_test (fun σ ↦ spin σ i * spin σ j)).comp
        (measurable_sumElim_bonds b)
    have hGb : ∃ B : ℝ, ∀ y : V → ℝ,
        |finiteGibbsMean (Sum.elim b y) (fun σ ↦ spin σ i * spin σ j)| ≤ B :=
      ⟨1, fun y ↦ abs_finiteGibbsMean_le _ _ 1 hspin⟩
    have e : (fun y : V → ℝ ↦ p.continuation b r y (fun σ ↦ spin σ i * spin σ j)) =
        fun y ↦ p.transition b r 1 y
          (fun z ↦ finiteGibbsMean (Sum.elim b z) (fun σ ↦ spin σ i * spin σ j)) :=
      funext fun y ↦ hCTT V p hp r hr0 b y (fun σ ↦ spin σ i * spin σ j)
    rw [e, hCTT V p hp q hq b x (fun σ ↦ spin σ i * spin σ j)]
    exact (hKA hk V p hp q hq r hr).2.1 1 h1r b x _ hG hGb

  have hcov_r : ∀ y : V → ℝ, p.covariance b r y i j + p.magnetization b r y i *
      p.magnetization b r y j = p.continuation b r y (fun σ ↦ spin σ i * spin σ j) := by
    intro y
    simp only [Trial.covariance]
    rw [← hmag r hr0 b y i, ← hmag r hr0 b y j]
    ring
  have e2 : (fun y : V → ℝ ↦ p.continuation b r y (fun σ ↦ spin σ i * spin σ j)) =
      fun y ↦ p.covariance b r y i j + p.magnetization b r y i * p.magnetization b r y j :=
    funext fun y ↦ (hcov_r y).symm

  have hcov_q : p.covariance b q x i j = p.continuation b q x (fun σ ↦ spin σ i * spin σ j) -
      p.magnetization b q x i * p.magnetization b q x j := by
    simp only [Trial.covariance]
    rw [← hmag q hq b x i, ← hmag q hq b x j]

  have hsum : p.transition b q r x (fun y ↦ p.covariance b r y i j) +
      p.transition b q r x (fun y ↦ p.magnetization b r y i * p.magnetization b r y j) =
      p.transition b q r x (fun y ↦ p.covariance b r y i j +
        p.magnetization b r y i * p.magnetization b r y j) := by
    have hIu := hTr _ hu_meas ⟨2, hu_bdd⟩
    have hIw := hTr _ hw_meas ⟨1, hw_bdd⟩
    have hIs := hTr (fun y ↦ p.covariance b r y i j + p.magnetization b r y i * p.magnetization b r y j)
      (hu_meas.add hw_meas)
      ⟨3, fun y ↦ (abs_add_le _ _).trans (by linarith [hu_bdd y, hw_bdd y])⟩
    rw [hIu.2, hIw.2, hIs.2]
    exact (integral_add hIu.1 hIw.1).symm
  rw [hcov_q, tower, e2, ← hsum]
  linarith [hh]

end SpinGlass.W.GC021
