-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.GC014.Calc

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC014

open SpinGlass.BP.GRID0 SpinGlass.BP.GC MeasureTheory Set
open scoped Classical ContDiff

theorem main : SpinGlass.BP.GC.HessianGenerator := by
  intro hSS hST hPC V _ p hCell hMag l u hcell b i j f r hr x
  have hlu : l < u := hcell.2.1
  have hS := (hCell l u hcell).smooth b
  have hslice : ∀ s ∈ Icc l u, ContDiff ℝ ∞ (p.potential b s) := by
    intro s hs
    have h1 : ContDiffOn ℝ ∞ (fun y : V → ℝ ↦ (s, y)) univ :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have h2 := hS.comp h1 (fun y (_ : y ∈ univ) ↦ (⟨hs, trivial⟩ : (s, y) ∈ Icc l u ×ˢ univ))
    exact contDiffOn_univ.mp h2
  have hU' : ∀ i : V, ContDiffOn ℝ ∞
      (Function.uncurry fun s y ↦ coordinatePartial (p.potential b s) y i) (Icc l u ×ˢ univ) :=
    fun i ↦ (hSS V l u (p.potential b) hlu hS [i]).1
  have hcomm : ∀ x, timePartial l u (fun s y ↦ fieldHessian (p.potential b s) y i j) r x =
      coordinatePartial (timePartial l u (fun s y ↦ coordinatePartial (p.potential b s) y i) r) x j :=
    fun x ↦ (hPC hSS hST V l u (fun s y ↦ coordinatePartial (p.potential b s) y i) hlu (hU' i)
      r hr x j j).2
  have hz : ∀ y, timePartial l u (fun s y' ↦ coordinatePartial (p.potential b s) y' i) r y +
      p.variances.2.1 / 2 * fieldLaplacian (fun y' ↦ coordinatePartial (p.potential b r) y' i) y +
      p.variances.2.1 * cumulative p.law l *
        ∑ k, coordinatePartial (p.potential b r) y k *
          coordinatePartial (fun y' ↦ coordinatePartial (p.potential b r) y' i) y k = 0 :=
    fun y ↦ hMag l u hcell b i r hr y
  have key := hessian_core (p.potential b r)
    (timePartial l u (fun s y ↦ coordinatePartial (p.potential b s) y i) r)
    (timePartial l u (fun s y ↦ fieldHessian (p.potential b s) y i j) r)
    p.variances.2.1 (cumulative p.law l) i j (hslice r hr) hcomm hz x
  unfold Trial.generator
  simp only [Matrix.mul_apply]
  exact key

end SpinGlass.W.GC014
