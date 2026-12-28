-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC010

open SpinGlass.BP.GC SpinGlass.BP.GRID0 Set Function
open scoped ContDiff Classical

theorem spatial_two {V : Type} [Fintype V] {l u : ℝ} {U : ℝ → (V → ℝ) → ℝ}
    (hSp : StripSpatialJets) (hlt : l < u)
    (hC : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc l u ×ˢ univ))
    {r : ℝ} (hr : r ∈ Icc l u) (x : V → ℝ) (a b : V) :
    spatialPartial [a, b] (U r) x =
      iteratedFDerivWithin ℝ 2 (Function.uncurry U) (Icc l u ×ˢ univ) (r, x)
        ![(0, Pi.single a 1), (0, Pi.single b 1)] := by
  have h := (hSp V l u U hlt hC [a, b]).2 r hr x
  refine h.trans ?_
  congr 1
  funext k
  fin_cases k <;> rfl

theorem main : SpinGlass.BP.GC.StripPartialCommutation := by
  intro hSp hT V _ l u U hlt hC r hr x i j
  have hS : UniqueDiffOn ℝ (Icc l u ×ˢ (univ : Set (V → ℝ))) :=
    (uniqueDiffOn_Icc hlt).prod uniqueDiffOn_univ
  have hmem : (r, x) ∈ Icc l u ×ˢ (univ : Set (V → ℝ)) := ⟨hr, mem_univ x⟩
  have hcl : (r, x) ∈ closure (interior (Icc l u ×ˢ (univ : Set (V → ℝ)))) := by
    rw [interior_prod_eq, closure_prod_eq, interior_Icc, closure_Ioo hlt.ne, interior_univ,
      closure_univ]
    exact hmem
  have hsymm : IsSymmSndFDerivWithinAt ℝ (Function.uncurry U) (Icc l u ×ˢ univ) (r, x) :=
    ContDiffWithinAt.isSymmSndFDerivWithinAt (hC.contDiffWithinAt hmem)
      (by simp [minSmoothness_of_isRCLikeNormedField]) hS hcl hmem
  constructor
  ·
    have h1 : fieldHessian (U r) x i j = spatialPartial [j, i] (U r) x := rfl
    have h2 : fieldHessian (U r) x j i = spatialPartial [i, j] (U r) x := rfl
    rw [h1, h2, spatial_two hSp hlt hC hr, spatial_two hSp hlt hC hr]
    exact hsymm.iteratedFDerivWithin_cons hS hmem
  ·
    have hC1 : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry U) (Icc l u ×ˢ univ))
        (Icc l u ×ˢ univ) := hC.fderivWithin hS (by simp)
    have hDF : HasFDerivWithinAt (fderivWithin ℝ (Function.uncurry U) (Icc l u ×ˢ univ))
        (fderivWithin ℝ (fderivWithin ℝ (Function.uncurry U) (Icc l u ×ˢ univ))
          (Icc l u ×ˢ univ) (r, x)) (Icc l u ×ˢ univ) (r, x) :=
      ((hC1.differentiableOn (by simp)) (r, x) hmem).hasFDerivWithinAt

    have key : ∀ m : Fin 2 → ℝ × (V → ℝ),
        iteratedFDerivWithin ℝ 2 (Function.uncurry U) (Icc l u ×ˢ univ) (r, x) m =
          fderivWithin ℝ (fderivWithin ℝ (Function.uncurry U) (Icc l u ×ˢ univ))
            (Icc l u ×ˢ univ) (r, x) (m 0) (m 1) := by
      intro m
      rw [iteratedFDerivWithin_succ_apply_right hS hmem,
        iteratedFDerivWithin_one_apply (hS.uniqueDiffWithinAt hmem)]
      rfl

    have hL : timePartial l u (fun s y ↦ coordinatePartial (U s) y i) r x =
        fderivWithin ℝ (fderivWithin ℝ (Function.uncurry U) (Icc l u ×ˢ univ))
          (Icc l u ×ˢ univ) (r, x) (1, 0) (0, Pi.single i 1) := by
      have jt := hT hSp V l u U hlt hC [i] r hr x
      unfold timePartial
      refine (jt.derivWithin (uniqueDiffOn_Icc hlt r hr)).trans ?_
      exact key _

    have hg : timePartial l u U r = fun y ↦
        fderivWithin ℝ (Function.uncurry U) (Icc l u ×ˢ univ) (r, y) (1, 0) := by
      funext y
      have j0 := hT hSp V l u U hlt hC [] r hr y
      have hmy : (r, y) ∈ Icc l u ×ˢ (univ : Set (V → ℝ)) := ⟨hr, mem_univ y⟩
      unfold timePartial
      refine (j0.derivWithin (uniqueDiffOn_Icc hlt r hr)).trans ?_
      exact iteratedFDerivWithin_one_apply (hS.uniqueDiffWithinAt hmy) _
    have hpath : HasDerivAt (fun t : ℝ ↦ ((r, Function.update x i t) : ℝ × (V → ℝ)))
        (0, Pi.single i 1) (x i) :=
      (hasDerivAt_const (x i) r).prodMk (hasDerivAt_update x i (x i))
    have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (x i) hDF
      (hpath.hasDerivWithinAt (s := univ)) (fun t _ ↦ ⟨hr, mem_univ _⟩)
      (by simp [Function.update_eq_self])
    have hcl2 := hcomp.clm_apply (hasDerivWithinAt_const (x i) univ ((1 : ℝ), (0 : V → ℝ)))
    have hfinal : deriv (fun t : ℝ ↦ fderivWithin ℝ (Function.uncurry U) (Icc l u ×ˢ univ)
          (r, Function.update x i t) (1, 0)) (x i) =
        fderivWithin ℝ (fderivWithin ℝ (Function.uncurry U) (Icc l u ×ˢ univ))
          (Icc l u ×ˢ univ) (r, x) (0, Pi.single i 1) (1, 0) := by
      have := hasDerivWithinAt_univ.mp hcl2
      simpa using this.deriv
    rw [hL, hg]
    unfold coordinatePartial
    rw [hfinal]
    exact hsymm (1, 0) (0, Pi.single i 1)
