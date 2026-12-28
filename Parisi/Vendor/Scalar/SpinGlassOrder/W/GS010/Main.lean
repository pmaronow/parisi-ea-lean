-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS010

open SpinGlass.BP.GS SpinGlass.BP.GRID0 Set Function
open scoped ContDiff Classical

noncomputable section

section Calculus

variable {V : Type} [Fintype V]

abbrev tiltStrip (V : Type) : Set (ℝ × (V → ℝ)) := Icc (0 : ℝ) 1 ×ˢ (univ : Set (V → ℝ))

omit [Fintype V] in
lemma uniqueDiffOn_tiltStrip : UniqueDiffOn ℝ (tiltStrip V) :=
  uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ

omit [Fintype V] in
lemma mem_tiltStrip {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (y : V → ℝ) :
    (θ, y) ∈ tiltStrip V :=
  ⟨hθ, mem_univ y⟩

omit [Fintype V] in
lemma mem_closure_interior_tiltStrip {p : ℝ × (V → ℝ)} (hp : p ∈ tiltStrip V) :
    p ∈ closure (interior (tiltStrip V)) := by
  obtain ⟨θ, y⟩ := p
  have hθ : θ ∈ Icc (0 : ℝ) 1 := hp.1
  rw [tiltStrip, interior_prod_eq, closure_prod_eq, interior_Icc, closure_Ioo zero_ne_one,
    interior_univ, closure_univ]
  exact ⟨hθ, mem_univ y⟩

lemma isSymm_tiltStrip {G : ℝ × (V → ℝ) → ℝ} (hG : ContDiffOn ℝ 2 G (tiltStrip V))
    {p : ℝ × (V → ℝ)} (hp : p ∈ tiltStrip V) :
    IsSymmSndFDerivWithinAt ℝ G (tiltStrip V) p :=
  ContDiffWithinAt.isSymmSndFDerivWithinAt (hG.contDiffWithinAt hp)
    (by simp [minSmoothness_of_isRCLikeNormedField]) uniqueDiffOn_tiltStrip
    (mem_closure_interior_tiltStrip hp) hp

lemma hasDerivWithinAt_slice {G : ℝ × (V → ℝ) → ℝ} (hG : ContDiffOn ℝ 1 G (tiltStrip V))
    (y : V → ℝ) :
    HasDerivWithinAt (fun θ ↦ G (θ, y)) (fderivWithin ℝ G (tiltStrip V) (0, y) (1, 0))
      (Icc (0 : ℝ) 1) 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF : HasFDerivWithinAt G (fderivWithin ℝ G (tiltStrip V) (0, y)) (tiltStrip V) (0, y) :=
    ((hG.differentiableOn (by norm_num)) (0, y) (mem_tiltStrip h0 y)).hasFDerivWithinAt
  have hpath : HasDerivAt (fun θ : ℝ ↦ ((θ, y) : ℝ × (V → ℝ))) (1, 0) 0 :=
    (HasDerivAt.prodMk (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) y))
  exact HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (x := (0 : ℝ)) hF
    (hpath.hasDerivWithinAt : HasDerivWithinAt _ _ (Icc (0 : ℝ) 1) 0)
    (fun θ hθ ↦ mem_tiltStrip hθ y) rfl

lemma coordinatePartial_eq_fderivWithin {G : ℝ × (V → ℝ) → ℝ}
    (hG : ContDiffOn ℝ 1 G (tiltStrip V)) (p : ℝ × (V → ℝ)) (hp : p ∈ tiltStrip V) (i : V) :
    coordinatePartial (fun z ↦ G (p.1, z)) p.2 i =
      fderivWithin ℝ G (tiltStrip V) p (0, Pi.single i 1) := by
  obtain ⟨θ, y⟩ := p
  have hθ : θ ∈ Icc (0 : ℝ) 1 := hp.1
  have hF : HasFDerivWithinAt G (fderivWithin ℝ G (tiltStrip V) (θ, y)) (tiltStrip V) (θ, y) :=
    ((hG.differentiableOn (by norm_num)) (θ, y) hp).hasFDerivWithinAt
  have hpath : HasDerivAt (fun t : ℝ ↦ ((θ, Function.update y i t) : ℝ × (V → ℝ)))
      (0, Pi.single i 1) (y i) :=
    (hasDerivAt_const (y i) θ).prodMk (hasDerivAt_update y i (y i))
  have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (y i) hF
    (hpath.hasDerivWithinAt : HasDerivWithinAt _ _ univ _)
    (fun t _ ↦ mem_tiltStrip hθ _) (by simp [Function.update_eq_self])
  have h := hasDerivWithinAt_univ.mp hcomp
  unfold coordinatePartial
  exact h.deriv

lemma contDiffOn_fderivWithin_apply {G : ℝ × (V → ℝ) → ℝ} (hG : ContDiffOn ℝ 3 G (tiltStrip V))
    (v : ℝ × (V → ℝ)) : ContDiffOn ℝ 2 (fun p ↦ fderivWithin ℝ G (tiltStrip V) p v) (tiltStrip V) :=
  (hG.fderivWithin uniqueDiffOn_tiltStrip (by norm_num)).clm_apply contDiffOn_const

lemma swap_partial {G : ℝ × (V → ℝ) → ℝ} (hG : ContDiffOn ℝ 2 G (tiltStrip V))
    {D : (V → ℝ) → ℝ}
    (hD : ∀ y, HasDerivWithinAt (fun θ ↦ G (θ, y)) (D y) (Icc (0 : ℝ) 1) 0)
    (x : V → ℝ) (i : V) :
    HasDerivWithinAt (fun θ ↦ coordinatePartial (fun z ↦ G (θ, z)) x i)
      (coordinatePartial D x i) (Icc (0 : ℝ) 1) 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hG1 : ContDiffOn ℝ 1 G (tiltStrip V) := hG.of_le (by norm_num)
  have hC1 : ContDiffOn ℝ 1 (fderivWithin ℝ G (tiltStrip V)) (tiltStrip V) :=
    hG.fderivWithin uniqueDiffOn_tiltStrip (by norm_num)
  have hmem : (0, x) ∈ tiltStrip V := mem_tiltStrip h0 x

  have hDW : D = fun y ↦ fderivWithin ℝ G (tiltStrip V) (0, y) (1, 0) := by
    funext y
    exact UniqueDiffWithinAt.eq_deriv (Icc (0 : ℝ) 1)
      (uniqueDiffOn_Icc_zero_one 0 h0) (hD y) (hasDerivWithinAt_slice hG1 y)

  have hFD : HasFDerivWithinAt (fderivWithin ℝ G (tiltStrip V))
      (fderivWithin ℝ (fderivWithin ℝ G (tiltStrip V)) (tiltStrip V) (0, x)) (tiltStrip V) (0, x) :=
    ((hC1.differentiableOn (by norm_num)) (0, x) hmem).hasFDerivWithinAt

  have hline : HasDerivWithinAt (fun θ : ℝ ↦ ((θ, x) : ℝ × (V → ℝ))) (1, 0)
      (Icc (0 : ℝ) 1) 0 :=
    (HasDerivAt.prodMk (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) x)).hasDerivWithinAt
  have hcompW := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (x := (0 : ℝ)) hFD hline
    (fun θ hθ ↦ mem_tiltStrip hθ x) rfl
  have hθside := hcompW.clm_apply
    (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (((0 : ℝ), Pi.single i 1) : ℝ × (V → ℝ)))

  have hFW := hFD.clm_apply (hasFDerivWithinAt_const ((1 : ℝ), (0 : V → ℝ)) (0, x) (tiltStrip V))
  have hWd : fderivWithin ℝ (fun p ↦ fderivWithin ℝ G (tiltStrip V) p (1, 0)) (tiltStrip V)
      (0, x) (0, Pi.single i 1) =
      fderivWithin ℝ (fderivWithin ℝ G (tiltStrip V)) (tiltStrip V) (0, x) (0, Pi.single i 1)
        (1, 0) := by
    rw [hFW.fderivWithin (uniqueDiffOn_tiltStrip.uniqueDiffWithinAt hmem)]
    simp
  have hsymm := isSymm_tiltStrip hG hmem (1, 0) (0, Pi.single i 1)
  have hlhs : coordinatePartial D x i =
      fderivWithin ℝ (fun p ↦ fderivWithin ℝ G (tiltStrip V) p (1, 0)) (tiltStrip V) (0, x)
        (0, Pi.single i 1) := by
    rw [hDW]
    exact coordinatePartial_eq_fderivWithin (G := fun p ↦ fderivWithin ℝ G (tiltStrip V) p (1, 0))
      (hC1.clm_apply contDiffOn_const) (0, x) hmem i
  have hc : HasDerivWithinAt (fun θ ↦ fderivWithin ℝ G (tiltStrip V) (θ, x) (0, Pi.single i 1))
      (fderivWithin ℝ (fderivWithin ℝ G (tiltStrip V)) (tiltStrip V) (0, x) (1, 0)
        (0, Pi.single i 1)) (Icc (0 : ℝ) 1) 0 := by
    simpa using hθside
  have hθfun : HasDerivWithinAt (fun θ ↦ coordinatePartial (fun z ↦ G (θ, z)) x i)
      (fderivWithin ℝ (fderivWithin ℝ G (tiltStrip V)) (tiltStrip V) (0, x) (1, 0)
        (0, Pi.single i 1)) (Icc (0 : ℝ) 1) 0 :=
    hc.congr (fun θ hθ ↦ coordinatePartial_eq_fderivWithin hG1 (θ, x) (mem_tiltStrip hθ x) i)
      (coordinatePartial_eq_fderivWithin hG1 (0, x) hmem i)
  rw [hlhs, hWd, ← hsymm]
  exact hθfun

lemma fieldLaplacian_eq_sum (f : (V → ℝ) → ℝ) (x : V → ℝ) :
    fieldLaplacian f x = ∑ i, coordinatePartial (fun y ↦ coordinatePartial f y i) x i :=
  rfl

end Calculus

theorem main : SpinGlass.BP.GS.MassDirectionLaplacianDerivative := by
  intro hK _hGrad V _ p hp η hη l u hcell r hr b x
  unfold GridKernel at hK
  have hsm := ((hK.2.2 V p hp).2.2.2.2.2.2.1 η hη l u hcell).1

  set G : ℝ × (V → ℝ) → ℝ := fun z ↦ ({ p with law := mix p.law η z.1 } : Trial V).potential b r z.2
    with hGdef
  have hφ : ContDiff ℝ ∞ (fun z : ℝ × (V → ℝ) ↦ (r, z.1, b, z.2)) :=
    contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hG3 : ContDiffOn ℝ 3 G (tiltStrip V) :=
    (hsm.comp hφ.contDiffOn (fun z (hz : z ∈ tiltStrip V) ↦ ⟨hr, hz.1, mem_univ _⟩)).of_le (by norm_num)
  have hG2 : ContDiffOn ℝ 2 G (tiltStrip V) := hG3.of_le (by norm_num)
  have hG1 : ContDiffOn ℝ 1 G (tiltStrip V) := hG3.of_le (by norm_num)

  set D : (V → ℝ) → ℝ := fun y ↦ fderivWithin ℝ G (tiltStrip V) (0, y) (1, 0) with hDdef
  have hD : ∀ y, HasDerivWithinAt (fun θ ↦ G (θ, y)) (D y) (Icc (0 : ℝ) 1) 0 :=
    fun y ↦ hasDerivWithinAt_slice hG1 y
  have hM : massDirection p η b r = D := by
    funext y
    exact (hD y).derivWithin (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩)
  rw [hM]
  have hfun : (fun θ ↦ fieldLaplacian ((mixtureTrial p η θ).potential b r) x) =
      fun θ ↦ ∑ i, coordinatePartial (fun y ↦ coordinatePartial (fun z ↦ G (θ, z)) y i) x i :=
    funext fun θ ↦ fieldLaplacian_eq_sum _ _
  rw [hfun, fieldLaplacian_eq_sum]

  have hterm : ∀ i : V, HasDerivWithinAt
      (fun θ ↦ coordinatePartial (fun y ↦ coordinatePartial (fun z ↦ G (θ, z)) y i) x i)
      (coordinatePartial (fun y ↦ coordinatePartial D y i) x i) (Icc (0 : ℝ) 1) 0 := by
    intro i
    have hGi : ContDiffOn ℝ 2
        (fun q : ℝ × (V → ℝ) ↦ coordinatePartial (fun z ↦ G (q.1, z)) q.2 i) (tiltStrip V) :=
      (contDiffOn_fderivWithin_apply hG3 (0, Pi.single i 1)).congr
        (fun q hq ↦ coordinatePartial_eq_fderivWithin hG1 q hq i)
    have hDi : ∀ y, HasDerivWithinAt (fun θ ↦ coordinatePartial (fun z ↦ G (θ, z)) y i)
        (coordinatePartial D y i) (Icc (0 : ℝ) 1) 0 :=
      fun y ↦ swap_partial hG2 hD y i
    exact swap_partial hGi hDi x i
  have hsum := HasDerivWithinAt.sum (u := (Finset.univ : Finset V))
    (A := fun i θ ↦ coordinatePartial (fun y ↦ coordinatePartial (fun z ↦ G (θ, z)) y i) x i)
    (A' := fun i ↦ coordinatePartial (fun y ↦ coordinatePartial D y i) x i)
    (fun i _ ↦ hterm i)
  convert hsum using 1
  funext θ
  simp [Finset.sum_apply]

end

end SpinGlass.W.GS010
