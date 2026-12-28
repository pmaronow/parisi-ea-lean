-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GK055.Jets

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK055

open SpinGlass.BP.GRID0 Set Filter
open scoped ContDiff Classical Topology

noncomputable section

variable {V : Type} [Fintype V]

abbrev Zt (V : Type) := ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))

def cellSet (l u : ℝ) : Set (Zt V) := Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ))))

def sl (r : ℝ) (b : Bond V → ℝ) (x : V → ℝ) : Zt V := (r, 0, b, x)

def inrW (V : Type) [Fintype V] : (V → ℝ) →L[ℝ] Zt V :=
  (ContinuousLinearMap.inr ℝ ℝ (ℝ × ((Bond V → ℝ) × (V → ℝ)))).comp
    ((ContinuousLinearMap.inr ℝ ℝ ((Bond V → ℝ) × (V → ℝ))).comp
      (ContinuousLinearMap.inr ℝ (Bond V → ℝ) (V → ℝ)))

theorem inrW_apply (x : V → ℝ) : inrW V x = (0, 0, 0, x) := by
  simp [inrW]

theorem norm_inrW_le (x : V → ℝ) : ‖inrW V x‖ ≤ ‖x‖ := by
  rw [inrW_apply]
  simp [Prod.norm_def]

theorem hasFDerivAt_sl (r : ℝ) (b : Bond V → ℝ) (x : V → ℝ) :
    HasFDerivAt (sl r b) (inrW V) x := by
  have hfun : sl r b = fun y ↦ inrW V y + ((r, 0, b, 0) : Zt V) := by
    funext y
    simp [sl, inrW_apply]
  rw [hfun]
  exact (inrW V).hasFDerivAt.add_const _

theorem continuous_sl {V : Type} [Fintype V] (b : Bond V → ℝ) : Continuous (fun q : ℝ × (V → ℝ) ↦ sl q.1 b q.2) := by
  unfold sl
  fun_prop

theorem sl_mem {V : Type} [Fintype V] {l u : ℝ} {r : ℝ} (hr : r ∈ Icc l u) (b : Bond V → ℝ) (x : V → ℝ) :
    sl r b x ∈ cellSet (V := V) l u :=
  ⟨hr, ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩⟩

theorem hasFDerivAt_comp_sl {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Zt V → F} {S : Set (Zt V)} (hG : DifferentiableOn ℝ G S) (r : ℝ) (b : Bond V → ℝ)
    (hmaps : ∀ y, sl r b y ∈ S) (x : V → ℝ) :
    HasFDerivAt (fun y ↦ G (sl r b y)) ((fderivWithin ℝ G S (sl r b x)).comp (inrW V)) x := by
  have h1 : HasFDerivWithinAt G (fderivWithin ℝ G S (sl r b x)) S (sl r b x) :=
    (hG _ (hmaps x)).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (G ∘ sl r b) ((fderivWithin ℝ G S (sl r b x)).comp (inrW V))
      univ x :=
    HasFDerivWithinAt.comp x h1 (hasFDerivAt_sl r b x).hasFDerivWithinAt (fun y _ ↦ hmaps y)
  exact hasFDerivWithinAt_univ.mp h2

theorem coordinatePartial_sl {Φ : Zt V → ℝ} {S : Set (Zt V)} (hΦ : DifferentiableOn ℝ Φ S)
    (r : ℝ) (b : Bond V → ℝ) (hmaps : ∀ y, sl r b y ∈ S) (x : V → ℝ) (i : V) :
    coordinatePartial (fun y ↦ Φ (sl r b y)) x i =
      fderivWithin ℝ Φ S (sl r b x) (inrW V (Pi.single i 1)) := by
  have hd : Differentiable ℝ (fun y ↦ Φ (sl r b y)) :=
    fun y ↦ (hasFDerivAt_comp_sl hΦ r b hmaps y).differentiableAt
  rw [coordinatePartial_eq_fderiv hd x i, (hasFDerivAt_comp_sl hΦ r b hmaps x).fderiv]
  rfl

theorem coordinatePartial_fderiv_sl {Φ : Zt V → ℝ} {S : Set (Zt V)} (hS : UniqueDiffOn ℝ S)
    (hΦ : ContDiffOn ℝ 2 Φ S) (r : ℝ) (b : Bond V → ℝ) (hmaps : ∀ y, sl r b y ∈ S)
    (w : Zt V) (x : V → ℝ) (j : V) :
    coordinatePartial (fun y ↦ fderivWithin ℝ Φ S (sl r b y) w) x j =
      fderivWithin ℝ (fderivWithin ℝ Φ S) S (sl r b x) (inrW V (Pi.single j 1)) w := by
  have hD : DifferentiableOn ℝ (fderivWithin ℝ Φ S) S :=
    (hΦ.fderivWithin (m := 1) hS (by norm_num)).differentiableOn (by norm_num)
  have hG : ∀ y, HasFDerivAt (fun y ↦ fderivWithin ℝ Φ S (sl r b y) w)
      (((ContinuousLinearMap.apply ℝ ℝ w).comp
        ((fderivWithin ℝ (fderivWithin ℝ Φ S) S (sl r b y)).comp (inrW V)))) y := fun y ↦
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y (hasFDerivAt_comp_sl hD r b hmaps y)
  have hd : Differentiable ℝ (fun y ↦ fderivWithin ℝ Φ S (sl r b y) w) :=
    fun y ↦ (hG y).differentiableAt
  rw [coordinatePartial_eq_fderiv hd x j, (hG x).fderiv]
  rfl

theorem fieldHessian_sl {Φ : Zt V → ℝ} {S : Set (Zt V)} (hS : UniqueDiffOn ℝ S)
    (hΦ : ContDiffOn ℝ 2 Φ S) (r : ℝ) (b : Bond V → ℝ) (hmaps : ∀ y, sl r b y ∈ S)
    (x : V → ℝ) (i j : V) :
    fieldHessian (fun y ↦ Φ (sl r b y)) x i j =
      fderivWithin ℝ (fderivWithin ℝ Φ S) S (sl r b x) (inrW V (Pi.single j 1))
        (inrW V (Pi.single i 1)) := by
  unfold fieldHessian
  have hfun : (fun y ↦ coordinatePartial (fun z ↦ Φ (sl r b z)) y i) =
      fun y ↦ fderivWithin ℝ Φ S (sl r b y) (inrW V (Pi.single i 1)) :=
    funext fun y ↦ coordinatePartial_sl (hΦ.differentiableOn (by norm_num)) r b hmaps y i
  rw [hfun]
  exact coordinatePartial_fderiv_sl hS hΦ r b hmaps _ x j

theorem continuousOn_fderivWithin_sl {Φ : Zt V → ℝ} {l u : ℝ} (hl : l < u)
    (hΦ : ContDiffOn ℝ 2 Φ (cellSet (V := V) l u)) (b : Bond V → ℝ) (w : Zt V) :
    ContinuousOn (fun q : ℝ × (V → ℝ) ↦ fderivWithin ℝ Φ (cellSet (V := V) l u) (sl q.1 b q.2) w)
      (Icc l u ×ˢ (univ : Set (V → ℝ))) := by
  have hS : UniqueDiffOn ℝ (cellSet (V := V) l u) :=
    (uniqueDiffOn_Icc hl).prod ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)
  have hc : ContinuousOn (fderivWithin ℝ Φ (cellSet (V := V) l u)) (cellSet (V := V) l u) :=
    hΦ.continuousOn_fderivWithin hS (by norm_num)
  have hcomp := hc.comp (continuous_sl b).continuousOn
    (fun (q : ℝ × (V → ℝ)) (hq : q ∈ Icc l u ×ˢ (univ : Set (V → ℝ))) ↦ sl_mem hq.1 b q.2)
  exact hcomp.clm_apply continuousOn_const

theorem continuousOn_fderivWithin_fderivWithin_sl {Φ : Zt V → ℝ} {l u : ℝ} (hl : l < u)
    (hΦ : ContDiffOn ℝ 2 Φ (cellSet (V := V) l u)) (b : Bond V → ℝ) (v w : Zt V) :
    ContinuousOn (fun q : ℝ × (V → ℝ) ↦
      fderivWithin ℝ (fderivWithin ℝ Φ (cellSet (V := V) l u)) (cellSet (V := V) l u) (sl q.1 b q.2) v w)
      (Icc l u ×ˢ (univ : Set (V → ℝ))) := by
  have hS : UniqueDiffOn ℝ (cellSet (V := V) l u) :=
    (uniqueDiffOn_Icc hl).prod ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)
  have hc : ContinuousOn (fderivWithin ℝ (fderivWithin ℝ Φ (cellSet (V := V) l u)) (cellSet (V := V) l u))
      (cellSet (V := V) l u) :=
    (hΦ.fderivWithin (m := 1) hS (by norm_num)).continuousOn_fderivWithin hS (by norm_num)
  have hcomp := hc.comp (continuous_sl b).continuousOn
    (fun (q : ℝ × (V → ℝ)) (hq : q ∈ Icc l u ×ˢ (univ : Set (V → ℝ))) ↦ sl_mem hq.1 b q.2)
  exact (hcomp.clm_apply continuousOn_const).clm_apply continuousOn_const

theorem norm_fderivWithin_le {Φ : Zt V → ℝ} {S : Set (Zt V)} {C : ℝ} (hS : UniqueDiffOn ℝ S)
    (hC : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ 1 Φ S z‖ ≤ C) (z : Zt V) (hz : z ∈ S) (v : Zt V) :
    ‖fderivWithin ℝ Φ S z v‖ ≤ C * ‖v‖ := by
  have h1 := norm_iteratedFDerivWithin_one Φ (hS.uniqueDiffWithinAt hz)
  have h2 := hC z hz
  rw [h1] at h2
  exact ((fderivWithin ℝ Φ S z).le_opNorm v).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

theorem norm_fderivWithin_fderivWithin_le {Φ : Zt V → ℝ} {S : Set (Zt V)} {C : ℝ}
    (hS : UniqueDiffOn ℝ S) (hC : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ 2 Φ S z‖ ≤ C) (z : Zt V)
    (hz : z ∈ S) (v w : Zt V) :
    ‖fderivWithin ℝ (fderivWithin ℝ Φ S) S z v w‖ ≤ C * ‖v‖ * ‖w‖ := by
  have hm : fderivWithin ℝ (fderivWithin ℝ Φ S) S z v w =
      iteratedFDerivWithin ℝ 2 Φ S z ![v, w] := by
    rw [iteratedFDerivWithin_two_apply Φ hS hz]
    simp
  have hbd := (iteratedFDerivWithin ℝ 2 Φ S z).le_opNorm ![v, w]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hbd
  have h2 := hC z hz
  rw [hm]
  calc ‖iteratedFDerivWithin ℝ 2 Φ S z ![v, w]‖
      ≤ ‖iteratedFDerivWithin ℝ 2 Φ S z‖ * (‖v‖ * ‖w‖) := hbd
    _ ≤ C * (‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = C * ‖v‖ * ‖w‖ := by ring

end

end SpinGlass.W.GK055
