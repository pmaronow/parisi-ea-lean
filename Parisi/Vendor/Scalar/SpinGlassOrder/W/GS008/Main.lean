-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS008

open SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.GS Set Function
open scoped Classical ContDiff

noncomputable section

def CellPotentialContDiffOn : Prop :=
  GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ η : OrderParameter, IsTrialGrid η p.levels →
    ∀ l u : ℝ, p.IsCell l u → ∀ (b : Bond V → ℝ) (x : V → ℝ),
      ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ (mixtureTrial p η z.1).potential b z.2 x)
        (Icc (0 : ℝ) 1 ×ˢ Icc l u)

theorem hasDerivWithinAt_line_fst (c : ℝ) (S : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun τ : ℝ ↦ ((τ, c) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) S t :=
  (hasDerivWithinAt_id t S).prodMk (hasDerivWithinAt_const t S c)

theorem hasDerivWithinAt_line_snd (c : ℝ) (S : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun τ : ℝ ↦ ((c, τ) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) S t :=
  (hasDerivWithinAt_const t S c).prodMk (hasDerivWithinAt_id t S)

theorem symm_slices (F : ℝ × ℝ → ℝ) {l u : ℝ} (hlt : l < u)
    (hC : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ Icc l u)) {r : ℝ} (hr : r ∈ Icc l u) :
    HasDerivWithinAt (fun θ ↦ derivWithin (fun s ↦ F (θ, s)) (Icc l u) r)
      (derivWithin (fun s ↦ derivWithin (fun θ ↦ F (θ, s)) (Icc (0 : ℝ) 1) 0) (Icc l u) r)
      (Icc (0 : ℝ) 1) 0 := by
  set D : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc l u with hDdef
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hlt)
  set G : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fderivWithin ℝ F D with hGdef
  have hFd : ∀ z ∈ D, HasFDerivWithinAt F (G z) D z := fun z hz ↦
    ((hC z hz).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hGd : ∀ z ∈ D, HasFDerivWithinAt G (fderivWithin ℝ G D z) D z := fun z hz ↦ by
    have hG0 : ContDiffOn ℝ 1 (fderivWithin ℝ F D) D := hC.fderivWithin hD (by norm_num)
    have hG1 : ContDiffWithinAt ℝ 1 G D z := hG0.contDiffWithinAt hz
    exact (hG1.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hr0 : ∀ s ∈ Icc l u, ((0 : ℝ), s) ∈ D := fun s hs ↦ ⟨left_mem_Icc.2 zero_le_one, hs⟩

  have hM : ∀ s ∈ Icc l u, derivWithin (fun θ ↦ F (θ, s)) (Icc (0 : ℝ) 1) 0 = G (0, s) (1, 0) := by
    intro s hs
    exact ((hFd (0, s) (hr0 s hs)).comp_hasDerivWithinAt (0 : ℝ)
      (hasDerivWithinAt_line_fst s (Icc (0 : ℝ) 1) 0)
      (fun θ hθ ↦ (show (θ, s) ∈ D from ⟨hθ, hs⟩))).derivWithin
      (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.2 zero_le_one))

  have hB : ∀ θ ∈ Icc (0 : ℝ) 1,
      derivWithin (fun s ↦ F (θ, s)) (Icc l u) r = G (θ, r) (0, 1) := by
    intro θ hθ
    exact ((hFd (θ, r) ⟨hθ, hr⟩).comp_hasDerivWithinAt r
      (hasDerivWithinAt_line_snd θ (Icc l u) r)
      (fun s hs ↦ (show (θ, s) ∈ D from ⟨hθ, hs⟩))).derivWithin
      (uniqueDiffOn_Icc hlt r hr)

  have hT : derivWithin (fun s ↦ derivWithin (fun θ ↦ F (θ, s)) (Icc (0 : ℝ) 1) 0) (Icc l u) r =
      fderivWithin ℝ G D (0, r) (0, 1) (1, 0) := by
    have hcongr : derivWithin (fun s ↦ derivWithin (fun θ ↦ F (θ, s)) (Icc (0 : ℝ) 1) 0)
        (Icc l u) r = derivWithin (fun s ↦ G (0, s) (1, 0)) (Icc l u) r :=
      derivWithin_congr (fun s hs ↦ hM s hs) (hM r hr)
    rw [hcongr]
    have h2 : HasDerivWithinAt (fun s ↦ G (0, s)) (fderivWithin ℝ G D (0, r) (0, 1))
        (Icc l u) r :=
      (hGd (0, r) (hr0 r hr)).comp_hasDerivWithinAt r
        (hasDerivWithinAt_line_snd 0 (Icc l u) r) (fun s hs ↦ hr0 s hs)
    have h3 := h2.clm_apply (hasDerivWithinAt_const r (Icc l u) ((1 : ℝ), (0 : ℝ)))
    rw [h3.derivWithin (uniqueDiffOn_Icc hlt r hr)]
    simp

  have hL : HasDerivWithinAt (fun θ ↦ derivWithin (fun s ↦ F (θ, s)) (Icc l u) r)
      (fderivWithin ℝ G D (0, r) (1, 0) (0, 1)) (Icc (0 : ℝ) 1) 0 := by
    have h4 : HasDerivWithinAt (fun θ ↦ G (θ, r)) (fderivWithin ℝ G D (0, r) (1, 0))
        (Icc (0 : ℝ) 1) 0 :=
      (hGd (0, r) ⟨left_mem_Icc.2 zero_le_one, hr⟩).comp_hasDerivWithinAt (0 : ℝ)
        (hasDerivWithinAt_line_fst r (Icc (0 : ℝ) 1) 0)
        (fun θ hθ ↦ (show (θ, r) ∈ D from ⟨hθ, hr⟩))
    have h5 := h4.clm_apply (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) ((0 : ℝ), (1 : ℝ)))
    have h6 : HasDerivWithinAt (fun θ ↦ G (θ, r) (0, 1))
        (fderivWithin ℝ G D (0, r) (1, 0) (0, 1)) (Icc (0 : ℝ) 1) 0 := by
      simpa using h5
    exact h6.congr (fun θ hθ ↦ hB θ hθ) (hB 0 (left_mem_Icc.2 zero_le_one))

  have hcl : ((0 : ℝ), r) ∈ closure (interior D) := by
    rw [hDdef, interior_prod_eq, closure_prod_eq, interior_Icc, interior_Icc,
      closure_Ioo zero_ne_one, closure_Ioo hlt.ne]
    exact ⟨left_mem_Icc.2 zero_le_one, hr⟩
  have hsymm : IsSymmSndFDerivWithinAt ℝ F D (0, r) :=
    ContDiffWithinAt.isSymmSndFDerivWithinAt (hC.contDiffWithinAt ⟨left_mem_Icc.2 zero_le_one, hr⟩)
      (by simp [minSmoothness_of_isRCLikeNormedField]) hD hcl ⟨left_mem_Icc.2 zero_le_one, hr⟩
  have hsymm' : fderivWithin ℝ G D (0, r) (1, 0) (0, 1) = fderivWithin ℝ G D (0, r) (0, 1) (1, 0) :=
    hsymm (1, 0) (0, 1)
  rw [hT, ← hsymm']
  exact hL

theorem main_of_residual (hR : CellPotentialContDiffOn) : MassDirectionTimeDerivative := by
  intro hK V _ p hp η hη l u hcell r hr b x
  exact symm_slices (fun z ↦ (mixtureTrial p η z.1).potential b z.2 x) hcell.2.1
    (hR hK V p hp η hη l u hcell b x) hr

theorem cellPotentialContDiffOn_of_gridKernel : CellPotentialContDiffOn := by
  intro hK V _ p hp η hη l u hcell b x
  have hU := ((hK.2.2 V p hp).2.2.2.2.2.2.1 η hη l u hcell).1
  have hc : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (z.2, (z.1, (b, x)))) :=
    contDiff_snd.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_const))
  have hmaps : MapsTo (fun z : ℝ × ℝ ↦ (z.2, (z.1, (b, x))))
      (Icc (0 : ℝ) 1 ×ˢ Icc l u)
      (Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ))))) := by
    intro z hz
    exact ⟨hz.2, ⟨hz.1, mem_univ _⟩⟩
  exact (hU.comp hc.contDiffOn hmaps).of_le (by norm_num)

theorem main : MassDirectionTimeDerivative :=
  main_of_residual cellPotentialContDiffOn_of_gridKernel

end

end SpinGlass.W.GS008
