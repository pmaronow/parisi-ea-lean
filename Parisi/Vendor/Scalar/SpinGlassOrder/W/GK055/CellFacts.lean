-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK055.Slice

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK055

open SpinGlass.BP.GRID0 SpinGlass.BP.GK Set Filter
open scoped ContDiff Classical Topology

noncomputable section

variable {V : Type} [Fintype V]

theorem norm_pi_single_le_one (i : V) : ‖(Pi.single i (1 : ℝ) : V → ℝ)‖ ≤ 1 := by
  rw [Pi.norm_single]
  simp

theorem uniqueDiffOn_cellSet {V : Type} [Fintype V] {l u : ℝ} (hl : l < u) : UniqueDiffOn ℝ (cellSet (V := V) l u) :=
  (uniqueDiffOn_Icc hl).prod ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)

theorem cell_slice_facts {l u : ℝ} (hl : l < u) {Φ : Zt V → ℝ}
    (hΦ : BoundedPositiveDerivativesOn (cellSet (V := V) l u) Φ) (b : Bond V → ℝ) :
    (∀ r ∈ Icc l u, ContDiff ℝ 2 (fun y ↦ Φ (sl r b y))) ∧
    ContinuousOn (fun q : ℝ × (V → ℝ) ↦ Φ (sl q.1 b q.2)) (Icc l u ×ˢ (univ : Set (V → ℝ))) ∧
    (∀ i : V, ContinuousOn (fun q : ℝ × (V → ℝ) ↦
      coordinatePartial (fun y ↦ Φ (sl q.1 b y)) q.2 i) (Icc l u ×ˢ (univ : Set (V → ℝ)))) ∧
    (∀ i j : V, ContinuousOn (fun q : ℝ × (V → ℝ) ↦
      fieldHessian (fun y ↦ Φ (sl q.1 b y)) q.2 i j) (Icc l u ×ˢ (univ : Set (V → ℝ)))) ∧
    (∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ r ∈ Icc l u, ∀ y : V → ℝ,
      (∀ i, |coordinatePartial (fun z ↦ Φ (sl r b z)) y i| ≤ C1) ∧
      ‖fderiv ℝ (fun z ↦ Φ (sl r b z)) y‖ ≤ C1) ∧
    (∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ r ∈ Icc l u, ∀ (y : V → ℝ) (i j : V),
      |fieldHessian (fun z ↦ Φ (sl r b z)) y i j| ≤ C2) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc l u, |Φ (sl r b 0)| ≤ M) := by
  have hS := uniqueDiffOn_cellSet (V := V) hl
  have hΦ2 : ContDiffOn ℝ 2 Φ (cellSet (V := V) l u) := hΦ.1.of_le (by simp)
  have hsl2 : ∀ r : ℝ, ContDiff ℝ 2 (sl (V := V) r b) := fun r ↦ by
    unfold sl
    fun_prop
  have hmapsT : MapsTo (fun q : ℝ × (V → ℝ) ↦ sl q.1 b q.2) (Icc l u ×ˢ (univ : Set (V → ℝ)))
      (cellSet (V := V) l u) :=
    fun q hq ↦ sl_mem hq.1 b q.2
  have hΦd : DifferentiableOn ℝ Φ (cellSet (V := V) l u) := hΦ2.differentiableOn (by norm_num)
  have hcontQ : ContinuousOn (fun q : ℝ × (V → ℝ) ↦ Φ (sl q.1 b q.2))
      (Icc l u ×ˢ (univ : Set (V → ℝ))) :=
    hΦ2.continuousOn.comp (continuous_sl b).continuousOn hmapsT
  refine ⟨?_, hcontQ, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact hΦ2.comp_contDiff (hsl2 r) (fun y ↦ sl_mem hr b y)
  · intro i
    refine (continuousOn_fderivWithin_sl hl hΦ2 b (inrW V (Pi.single i 1))).congr ?_
    rintro ⟨r, y⟩ hq
    exact coordinatePartial_sl hΦd r b
      (fun y' ↦ sl_mem hq.1 b y') y i
  · intro i j
    refine (continuousOn_fderivWithin_fderivWithin_sl hl hΦ2 b
      (inrW V (Pi.single j 1)) (inrW V (Pi.single i 1))).congr ?_
    rintro ⟨r, y⟩ hq
    exact fieldHessian_sl hS hΦ2 r b (fun y' ↦ sl_mem hq.1 b y') y i j
  · obtain ⟨C1, hC1⟩ := hΦ.2 1 one_pos
    refine ⟨max C1 0, le_max_right _ _, fun r hr y ↦ ⟨fun i ↦ ?_, ?_⟩⟩
    · have hmem : sl r b y ∈ cellSet (V := V) l u := sl_mem hr b y
      rw [coordinatePartial_sl hΦd r b
        (fun y' ↦ sl_mem hr b y') y i, ← Real.norm_eq_abs]
      have hv : ‖inrW V (Pi.single i 1)‖ ≤ 1 := (norm_inrW_le _).trans (norm_pi_single_le_one i)
      exact (norm_fderivWithin_le hS hC1 (sl r b y) hmem (inrW V (Pi.single i 1))).trans
        (mul_le_mul (le_max_left _ _) hv (norm_nonneg _) (le_max_right _ _) |>.trans
          (by simp))
    · refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun v ↦ ?_
      rw [(hasFDerivAt_comp_sl hΦd r b (fun y' ↦ sl_mem hr b y') y).fderiv]
      exact (norm_fderivWithin_le hS hC1 (sl r b y) (sl_mem hr b y) (inrW V v)).trans
        (mul_le_mul (le_max_left _ _) (norm_inrW_le v) (norm_nonneg _) (le_max_right _ _))
  · obtain ⟨C2, hC2⟩ := hΦ.2 2 two_pos
    refine ⟨max C2 0, le_max_right _ _, fun r hr y i j ↦ ?_⟩
    have hmem : sl r b y ∈ cellSet (V := V) l u := sl_mem hr b y
    rw [fieldHessian_sl hS hΦ2 r b (fun y' ↦ sl_mem hr b y') y i j, ← Real.norm_eq_abs]
    have hv : ‖inrW V (Pi.single j 1)‖ ≤ 1 := (norm_inrW_le _).trans (norm_pi_single_le_one j)
    have hw : ‖inrW V (Pi.single i 1)‖ ≤ 1 := (norm_inrW_le _).trans (norm_pi_single_le_one i)
    refine (norm_fderivWithin_fderivWithin_le hS hC2 (sl r b y) hmem _ _).trans ?_
    have h0 : 0 ≤ max C2 0 := le_max_right _ _
    calc C2 * ‖inrW V (Pi.single j 1)‖ * ‖inrW V (Pi.single i 1)‖
        ≤ max C2 0 * 1 * 1 :=
          mul_le_mul (mul_le_mul (le_max_left _ _) hv (norm_nonneg _) (le_max_right _ _)) hw
            (norm_nonneg _) (mul_nonneg (le_max_right _ _) zero_le_one)
      _ = max C2 0 := by ring
  · have hcr : ContinuousOn (fun r : ℝ ↦ Φ (sl r b 0)) (Icc l u) :=
      hcontQ.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr ↦ ⟨hr, mem_univ _⟩)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcr
    refine ⟨max M 0, le_max_right _ _, fun r hr ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hM r hr).trans (le_max_left _ _)

end

end SpinGlass.W.GK055
