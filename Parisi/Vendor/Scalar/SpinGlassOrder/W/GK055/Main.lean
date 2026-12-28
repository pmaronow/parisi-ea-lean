-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK055.Expo

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK055

open SpinGlass.BP.GRID0 SpinGlass.BP.GK Set Filter MeasureTheory
open scoped ContDiff Classical Topology

noncomputable section

theorem mix_self_zero (ν : OrderParameter) : SpinGlass.BP.GRID0.mix ν ν 0 = ν := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  apply ProbabilityMeasure.toMeasure_injective
  simp [SpinGlass.BP.GRID0.mix, h0]

theorem main : SpinGlass.BP.GK.GeneratorProductRule := by
  intro V _ p hp l u hcell hreg hback f dt hf b
  dsimp only
  have hl : l < u := hcell.2.1
  have hc : 0 ≤ p.variances.2.1 := hp.2.1.2.1

  set Φ : Zt V → ℝ := fun z ↦
    ({ p with law := SpinGlass.BP.GRID0.mix p.law p.law z.2.1 } : Trial V).potential z.2.2.1 z.1
      z.2.2.2 with hΦdef
  have hΦreg : BoundedPositiveDerivativesOn (cellSet (V := V) l u) Φ := by
    unfold CellMixtureRegularity at hreg
    exact hreg
  have hU : ∀ r y, p.potential b r y = Φ (sl r b y) := by
    intro r y
    show p.potential b r y = ({ p with law := SpinGlass.BP.GRID0.mix p.law p.law 0 } : Trial V).potential b r y
    rw [mix_self_zero]
  have hUfun : ∀ r, p.potential b r = fun y ↦ Φ (sl r b y) := fun r ↦ funext (hU r)
  obtain ⟨hcd, hcontQ, hcontD, hcontH, ⟨C1, hC1, hC1b⟩, ⟨C2, hC2, hC2b⟩, ⟨M, hM, hMb⟩⟩ :=
    cell_slice_facts hl hΦreg b

  have hUd : ∀ r ∈ Icc l u, ContDiff ℝ 2 (p.potential b r) := fun r hr ↦ by
    rw [hUfun r]
    exact hcd r hr
  have hUc : ContinuousOn (fun q : ℝ × (V → ℝ) ↦ p.potential b q.1 q.2)
      (Icc l u ×ˢ (univ : Set (V → ℝ))) := by
    simp only [hU]
    exact hcontQ
  have hUg : ∀ i, ContinuousOn (fun q : ℝ × (V → ℝ) ↦ coordinatePartial (p.potential b q.1) q.2 i)
      (Icc l u ×ˢ (univ : Set (V → ℝ))) := by
    intro i
    have : (fun q : ℝ × (V → ℝ) ↦ coordinatePartial (p.potential b q.1) q.2 i) =
        fun q ↦ coordinatePartial (fun y ↦ Φ (sl q.1 b y)) q.2 i := by
      funext q
      rw [hUfun q.1]
    rw [this]
    exact hcontD i
  have hUH : ∀ i j, ContinuousOn (fun q : ℝ × (V → ℝ) ↦ fieldHessian (p.potential b q.1) q.2 i j)
      (Icc l u ×ˢ (univ : Set (V → ℝ))) := by
    intro i j
    have : (fun q : ℝ × (V → ℝ) ↦ fieldHessian (p.potential b q.1) q.2 i j) =
        fun q ↦ fieldHessian (fun y ↦ Φ (sl q.1 b y)) q.2 i j := by
      funext q
      rw [hUfun q.1]
    rw [this]
    exact hcontH i j

  have hgrad : ∀ r ∈ Icc l u, ∀ y i, |coordinatePartial (p.potential b r) y i| ≤ C1 := by
    intro r hr y i
    rw [hUfun r]
    exact (hC1b r hr y).1 i
  have hHess : ∀ r ∈ Icc l u, ∀ y i j, |fieldHessian (p.potential b r) y i j| ≤ C2 := by
    intro r hr y i j
    rw [hUfun r]
    exact hC2b r hr y i j

  have hgrow : ∀ r ∈ Icc l u, ∀ y, |p.potential b r y| ≤ M + C1 * ‖y‖ := by
    intro r hr y
    have hd : Differentiable ℝ (p.potential b r) := (hUd r hr).differentiable (by norm_num)
    have hbd : ∀ z, ‖fderiv ℝ (p.potential b r) z‖ ≤ C1 := by
      intro z
      rw [hUfun r]
      exact (hC1b r hr z).2
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := p.potential b r) (s := univ)
      (x := 0) (y := y) (fun z _ ↦ hd z) (fun z _ ↦ hbd z) convex_univ (mem_univ _) (mem_univ _)
    have h0 : |p.potential b r 0| ≤ M := by
      rw [hU r 0]
      exact hMb r hr
    have hsub : ‖p.potential b r y‖ ≤ ‖p.potential b r y - p.potential b r 0‖ + ‖p.potential b r 0‖ := by
      have := norm_add_le (p.potential b r y - p.potential b r 0) (p.potential b r 0)
      simpa using this
    rw [sub_zero] at h
    calc |p.potential b r y| = ‖p.potential b r y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖p.potential b r y - p.potential b r 0‖ + ‖p.potential b r 0‖ := hsub
      _ ≤ C1 * ‖y‖ + M := add_le_add h (by rw [Real.norm_eq_abs]; exact h0)
      _ = M + C1 * ‖y‖ := by ring

  have hWform : ∀ r y, backwardRate p b (cumulative p.law l) r y =
      -(p.variances.2.1 / 2) * (fieldLaplacian (p.potential b r) y +
        cumulative p.law l * ∑ i, coordinatePartial (p.potential b r) y i ^ 2) := fun r y ↦ rfl
  have hWc : ContinuousOn (fun q : ℝ × (V → ℝ) ↦ backwardRate p b (cumulative p.law l) q.1 q.2)
      (Icc l u ×ˢ (univ : Set (V → ℝ))) := by
    have : (fun q : ℝ × (V → ℝ) ↦ backwardRate p b (cumulative p.law l) q.1 q.2) =
        fun q ↦ -(p.variances.2.1 / 2) * (∑ i, fieldHessian (p.potential b q.1) q.2 i i +
          cumulative p.law l * ∑ i, coordinatePartial (p.potential b q.1) q.2 i ^ 2) := by
      funext q
      rw [hWform q.1 q.2, fieldLaplacian_eq_sum]
    rw [this]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.add ?_ ?_)
    · exact continuousOn_finsetSum _ fun i _ ↦ hUH i i
    · exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ (hUg i).pow 2)

  obtain ⟨hfreg, hfcont, Cf0, hCf0⟩ := hf
  have hfd : ∀ r ∈ Icc l u, ContDiff ℝ 2 (f r) := fun r hr ↦ (hfreg r hr).1
  have hfb : ∀ r ∈ Icc l u, ∀ x : V → ℝ, |f r x| ≤ max Cf0 0 ∧ |dt r x| ≤ max Cf0 0 ∧
      (∀ i, |coordinatePartial (f r) x i| ≤ max Cf0 0) ∧
      (∀ i j, |fieldHessian (f r) x i j| ≤ max Cf0 0) := by
    intro r hr x
    obtain ⟨h1, h2, h3, h4⟩ := hCf0 r hr x
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _),
      fun i ↦ (h3 i).trans (le_max_left _ _), fun i j ↦ (h4 i j).trans (le_max_left _ _)⟩

  have hUt : ∀ r ∈ Icc l u, ∀ y, HasDerivWithinAt (fun t ↦ p.potential b t y)
      (backwardRate p b (cumulative p.law l) r y) (Icc l u) r :=
    fun r hr y ↦ hback r hr b y
  have hft : ∀ r ∈ Icc l u, ∀ y, HasDerivWithinAt (fun t ↦ f t y) (dt r y) (Icc l u) r :=
    fun r hr y ↦ (hfreg r hr).2 y
  have hWgen : ∀ r y, backwardRate p b (cumulative p.law l) r y =
      -(p.variances.2.1 / 2) * (fieldLaplacian (p.potential b r) y +
        cumulative p.law l * ∑ i, coordinatePartial (p.potential b r) y i ^ 2) := hWform
  obtain ⟨Cb, hCb0, hCb⟩ := expMul_bounds (l := l) (u := u) (a := cumulative p.law l)
    (c := p.variances.2.1) (Cf := max Cf0 0) (M := M) (C1 := C1) (C2 := C2)
    (U := fun r y ↦ p.potential b r y) (W := fun r y ↦ backwardRate p b (cumulative p.law l) r y)
    (f := f) (dt := dt) hc (le_max_right _ _) hM hC1 hC2 hUd hfd hgrad hHess hgrow
    (fun r y ↦ hWgen r y) hfb
  refine ⟨⟨fun r hr ↦ ⟨?_, fun x ↦ ?_⟩, ?_, ⟨Cb, hCb0, fun r hr x ↦ ?_⟩⟩, fun r hr y ↦ ?_⟩
  · exact (Real.contDiff_exp.comp (contDiff_const.mul (hUd r hr))).mul (hfd r hr)
  · exact hasDerivWithinAt_expMul hUt hft hr x
  · exact continuousOn_expMul_tuple (hUd := hUd) (hfd := hfd) hUc hUg hUH hWc hfcont
  · dsimp only
    exact hCb r hr x
  · have key := generator_identity (a := cumulative p.law l) (c := p.variances.2.1)
      (U := p.potential b r) (f := f r) (dtv := dt r y) (W := backwardRate p b (cumulative p.law l) r y)
      (hUd r hr) (hfd r hr) y (hWgen r y)
    unfold Trial.generator Trial.magnetization
    exact key

end

end SpinGlass.W.GK055
