-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK051.Growth
public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK051

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Classical

noncomputable section

variable {V : Type} [Fintype V]

theorem gridHeat_sum_mul (ρ : ℝ) (x : V → ℝ) (w : (V → ℝ) → ℝ) {ι : Type} (s : Finset ι)
    (α : ι → ℝ) (H : ι → (V → ℝ) → ℝ)
    (hint : ∀ k ∈ s, Integrable
      (fun z : V → ℝ ↦ w (fun i ↦ x i + Real.sqrt ρ * z i) * H k (fun i ↦ x i + Real.sqrt ρ * z i))
      (SpinGlass.standardGaussianVector V)) :
    SpinGlass.gridHeat ρ (fun y ↦ w y * ∑ k ∈ s, α k * H k y) x =
      ∑ k ∈ s, α k * SpinGlass.gridHeat ρ (fun y ↦ w y * H k y) x := by
  unfold SpinGlass.gridHeat
  have hpt : ∀ z : V → ℝ, w (fun i ↦ x i + Real.sqrt ρ * z i) *
      ∑ k ∈ s, α k * H k (fun i ↦ x i + Real.sqrt ρ * z i) =
      ∑ k ∈ s, α k * (w (fun i ↦ x i + Real.sqrt ρ * z i) * H k (fun i ↦ x i + Real.sqrt ρ * z i)) := by
    intro z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [hpt]
  rw [integral_finsetSum s (fun k hk ↦ (hint k hk).const_mul (α k))]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

theorem history_cont_bound {ν : OrderParameter}
    (hH : SpinGlass.BP.GK.ContinuousHistoryMean V ν) {c : ℝ} (hc : 0 ≤ c) (b : Bond V → ℝ)
    (tail levels : List ℝ) (g : ℝ × ((Bond V → ℝ) × (V → ℝ)) → ℝ)
    (hg : ContinuousOn g (Ici 0 ×ˢ univ)) (M : ℝ) (hM : ∀ z ∈ Ici 0 ×ˢ univ, |g z| ≤ M) :
    Continuous (fun y : V → ℝ ↦
      SpinGlass.gridHistoryMean b c ν tail (fun y' ↦ g (c, b, y')) levels y) ∧
    ∀ y : V → ℝ, |SpinGlass.gridHistoryMean b c ν tail (fun y' ↦ g (c, b, y')) levels y| ≤ M := by
  obtain ⟨hIc, hIb⟩ := hH tail levels g hg M hM
  refine ⟨?_, fun y ↦ hIb (c, b, y) ⟨hc, mem_univ _⟩⟩
  exact hIc.comp_continuous (f := fun y : V → ℝ ↦ (c, b, y)) (by fun_prop)
    (fun y ↦ ⟨hc, mem_univ _⟩)

theorem tilted_sum {ν : OrderParameter} {c : ℝ} (b : Bond V → ℝ) (q r : ℝ) (tl : List ℝ)
    (x : V → ℝ) {ι : Type} (s : Finset ι) (α : ι → ℝ) (H : ι → (V → ℝ) → ℝ)
    (hHc : ∀ k ∈ s, Continuous (H k)) (hHb : ∀ k ∈ s, ∃ M : ℝ, ∀ y, |H k y| ≤ M) :
    SpinGlass.tiltedGridStep b c ν q r tl x (fun y ↦ ∑ k ∈ s, α k * H k y) =
      ∑ k ∈ s, α k * SpinGlass.tiltedGridStep b c ν q r tl x (H k) := by

  obtain ⟨E, κ, hE, hκ, hw⟩ := exp_linBound_upper (finiteGridValue_linBound b c ν (r :: tl))
    (SpinGlass.cumulative ν q) (SpinGlass.finiteGridValue b c ν (q :: r :: tl) x)
  have hwc : Continuous (fun y : V → ℝ ↦ Real.exp (SpinGlass.cumulative ν q *
      (SpinGlass.finiteGridValue b c ν (r :: tl) y - SpinGlass.finiteGridValue b c ν (q :: r :: tl) x))) :=
    Real.continuous_exp.comp (continuous_const.mul ((finiteGridValue_linBound b c ν (r :: tl)).1.sub
      continuous_const))
  unfold SpinGlass.tiltedGridStep
  dsimp only
  refine (gridHeat_sum_mul _ x _ s α H ?_).trans ?_
  · intro k hk
    obtain ⟨M, hM⟩ := hHb k hk
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have hbound : ∀ y : V → ℝ, |Real.exp (SpinGlass.cumulative ν q *
        (SpinGlass.finiteGridValue b c ν (r :: tl) y - SpinGlass.finiteGridValue b c ν (q :: r :: tl) x)) *
        H k y| ≤ (E * M) * Real.exp (κ * ‖y‖) := by
      intro y
      rw [abs_mul]
      calc |Real.exp _| * |H k y| ≤ (E * Real.exp (κ * ‖y‖)) * M :=
            mul_le_mul (hw y) (hM y) (abs_nonneg _) (mul_nonneg hE (Real.exp_pos _).le)
        _ = (E * M) * Real.exp (κ * ‖y‖) := by ring
    exact integrable_shift (hwc.mul (hHc k hk)) (mul_nonneg hE hM0) hκ hbound _ x
  · exact Finset.sum_congr rfl fun k _ ↦ rfl

theorem gridHistoryMean_linear {ν : OrderParameter}
    (hH : SpinGlass.BP.GK.ContinuousHistoryMean V ν) {c : ℝ} (hc : 0 ≤ c) (b : Bond V → ℝ)
    (tail : List ℝ) {ι : Type} (s : Finset ι) (α : ι → ℝ)
    (g : ι → ℝ × ((Bond V → ℝ) × (V → ℝ)) → ℝ)
    (hg : ∀ k ∈ s, ContinuousOn (g k) (Ici 0 ×ˢ univ) ∧
      ∃ M : ℝ, ∀ z ∈ Ici 0 ×ˢ univ, |g k z| ≤ M) :
    ∀ (E : List ℝ) (x : V → ℝ),
      SpinGlass.gridHistoryMean b c ν tail (fun y ↦ ∑ k ∈ s, α k * g k (c, b, y)) E x =
        ∑ k ∈ s, α k * SpinGlass.gridHistoryMean b c ν tail (fun y ↦ g k (c, b, y)) E x := by
  intro E
  induction E with
  | nil =>
    intro x
    simp only [SpinGlass.gridHistoryMean]
  | cons q E' ih =>
    cases E' with
    | nil =>
      intro x
      simp only [SpinGlass.gridHistoryMean]
    | cons r E'' =>
      intro x

      have hHcb : ∀ k ∈ s, Continuous (fun y : V → ℝ ↦
            SpinGlass.gridHistoryMean b c ν tail (fun y' ↦ g k (c, b, y')) (r :: E'') y) ∧
          ∃ M : ℝ, ∀ y : V → ℝ,
            |SpinGlass.gridHistoryMean b c ν tail (fun y' ↦ g k (c, b, y')) (r :: E'') y| ≤ M := by
        intro k hk
        obtain ⟨hgc, M, hM⟩ := hg k hk
        obtain ⟨h1, h2⟩ := history_cont_bound hH hc b tail (r :: E'') (g k) hgc M hM
        exact ⟨h1, M, h2⟩
      have hfun : SpinGlass.gridHistoryMean b c ν tail (fun y ↦ ∑ k ∈ s, α k * g k (c, b, y))
          (r :: E'') = fun y ↦ ∑ k ∈ s, α k *
            SpinGlass.gridHistoryMean b c ν tail (fun y' ↦ g k (c, b, y')) (r :: E'') y :=
        funext ih
      simp only [SpinGlass.gridHistoryMean]
      rw [hfun]
      rw [tilted_sum b q r (E'' ++ tail) x s α _ (fun k hk ↦ (hHcb k hk).1)
        (fun k hk ↦ (hHcb k hk).2)]

end

end SpinGlass.W.GK051
