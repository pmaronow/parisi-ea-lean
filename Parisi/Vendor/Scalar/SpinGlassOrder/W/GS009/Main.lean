-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS009

open SpinGlass.BP.GRID0 SpinGlass.BP.GS MeasureTheory Set Function
open scoped Classical ContDiff

theorem mixed_commute (F : ℝ × ℝ → ℝ)
    (hF : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (s0 : ℝ) :
    HasDerivWithinAt (fun θ ↦ deriv (fun s ↦ F (θ, s)) s0)
      (deriv (fun s ↦ derivWithin (fun θ ↦ F (θ, s)) (Icc (0 : ℝ) 1) 0) s0)
      (Icc (0 : ℝ) 1) 0 := by
  have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ
  have hmemS : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, (θ, s) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun θ hθ s ↦ ⟨hθ, mem_univ s⟩
  have hp0 : ((0 : ℝ), s0) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    hmemS 0 ⟨le_rfl, zero_le_one⟩ s0
  have hcl : ((0 : ℝ), s0) ∈ closure (interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
    rw [interior_prod_eq, closure_prod_eq, interior_Icc, closure_Ioo zero_ne_one, interior_univ,
      closure_univ]
    exact hp0

  have hF1 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      HasFDerivWithinAt F (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) p)
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) p := fun p hp ↦
    ((hF.differentiableOn (by norm_num)) p hp).hasFDerivWithinAt
  have hD : ContDiffOn ℝ 1 (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := hF.fderivWithin hS (by norm_num)
  have hD' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      HasFDerivWithinAt (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
        (fderivWithin ℝ (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) p)
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) p := fun p hp ↦
    ((hD.differentiableOn (by norm_num)) p hp).hasFDerivWithinAt

  have hsymm := ContDiffWithinAt.isSymmSndFDerivWithinAt (hF.contDiffWithinAt hp0)
    (by simp [minSmoothness_of_isRCLikeNormedField]) hS hcl hp0

  have hA : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ,
      HasDerivAt (fun t ↦ F (θ, t)) (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (θ, s)
        (0, 1)) s := by
    intro θ hθ s
    have hcd : HasDerivAt (fun t : ℝ ↦ ((θ, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s θ).prodMk (hasDerivAt_id' s)
    have hc := hcd.hasDerivWithinAt (s := univ)
    have hmaps : MapsTo (fun t : ℝ ↦ ((θ, t) : ℝ × ℝ)) univ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
      fun t _ ↦ hmemS θ hθ t
    exact hasDerivWithinAt_univ.mp ((hF1 (θ, s) (hmemS θ hθ s)).comp_hasDerivWithinAt s hc hmaps)

  have hB : ∀ s : ℝ, HasDerivWithinAt (fun θ ↦ F (θ, s))
      (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (0, s) (1, 0)) (Icc (0 : ℝ) 1) 0 := by
    intro s
    have hcd : HasDerivAt (fun θ : ℝ ↦ ((θ, s) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s)
    have hc := hcd.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have hmaps : MapsTo (fun θ : ℝ ↦ ((θ, s) : ℝ × ℝ)) (Icc (0 : ℝ) 1)
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun θ hθ ↦ hmemS θ hθ s
    exact (hF1 (0, s) (hmemS 0 ⟨le_rfl, zero_le_one⟩ s)).comp_hasDerivWithinAt 0 hc hmaps
  have hBs : (fun s ↦ derivWithin (fun θ ↦ F (θ, s)) (Icc (0 : ℝ) 1) 0) =
      fun s ↦ fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (0, s) (1, 0) :=
    funext fun s ↦ (hB s).derivWithin (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩)

  have hsrc : HasDerivWithinAt (fun θ ↦ fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
      (θ, s0) (0, 1))
      (fderivWithin ℝ (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (0, s0) (1, 0) (0, 1))
      (Icc (0 : ℝ) 1) 0 := by
    have hcd : HasDerivAt (fun θ : ℝ ↦ ((θ, s0) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s0)
    have hc := hcd.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have hmaps : MapsTo (fun θ : ℝ ↦ ((θ, s0) : ℝ × ℝ)) (Icc (0 : ℝ) 1)
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun θ hθ ↦ hmemS θ hθ s0
    have hcomp := (hD' (0, s0) hp0).comp_hasDerivWithinAt 0 hc hmaps
    have h := hcomp.clm_apply (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) ((0 : ℝ), (1 : ℝ)))
    simpa using h

  have hdsrc : HasDerivAt (fun s ↦ fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (0, s)
      (1, 0))
      (fderivWithin ℝ (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (0, s0) (0, 1) (1, 0)) s0 := by
    have hcd : HasDerivAt (fun s : ℝ ↦ ((0, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) s0 :=
      (hasDerivAt_const s0 (0 : ℝ)).prodMk (hasDerivAt_id' s0)
    have hc := hcd.hasDerivWithinAt (s := univ)
    have hmaps : MapsTo (fun s : ℝ ↦ ((0, s) : ℝ × ℝ)) univ
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun s _ ↦ hmemS 0 ⟨le_rfl, zero_le_one⟩ s
    have hcomp := (hD' (0, s0) hp0).comp_hasDerivWithinAt s0 hc hmaps
    have h := hasDerivWithinAt_univ.mp
      (hcomp.clm_apply (hasDerivWithinAt_const s0 univ ((1 : ℝ), (0 : ℝ))))
    simpa using h
  have hsrc' : HasDerivWithinAt (fun θ ↦ deriv (fun s ↦ F (θ, s)) s0)
      (fderivWithin ℝ (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (0, s0) (1, 0) (0, 1))
      (Icc (0 : ℝ) 1) 0 :=
    hsrc.congr (fun θ hθ ↦ (hA θ hθ s0).deriv) (hA 0 ⟨le_rfl, zero_le_one⟩ s0).deriv
  rw [hBs, hdsrc.deriv]
  rw [hsymm (1, 0) (0, 1)] at hsrc'
  exact hsrc'

theorem main : SpinGlass.BP.GS.MassDirectionGradientDerivative := by
  intro hK V _ p hp η hη l u hcell r hr b x i
  have hU := ((hK.2.2 V p hp).2.2.2.2.2.2.1 η hη l u hcell).1
  have hc : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (r, z.1, b, update x i z.2)) :=
    contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk
      ((contDiff_update _ x i).comp contDiff_snd)))
  have hmaps : MapsTo (fun z : ℝ × ℝ ↦ (r, z.1, b, update x i z.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
      (Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ((Bond V → ℝ) × (V → ℝ))))) :=
    fun z hz ↦ ⟨hr, hz.1, mem_univ _⟩
  have hF : ContDiffOn ℝ 2
      (fun z : ℝ × ℝ ↦ ({ p with law := mix p.law η z.1 } : Trial V).potential b r
        (update x i z.2)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (hU.comp hc.contDiffOn hmaps).of_le (by simp)
  exact mixed_commute _ hF (x i)

end SpinGlass.W.GS009
