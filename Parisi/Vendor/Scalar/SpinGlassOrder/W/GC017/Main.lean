-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC017

open MeasureTheory Set intervalIntegral
open SpinGlass.BP.GRID0

def CellHyp (F f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (l u : ℝ) : Prop :=
  (∀ s ∈ Icc l u, HasDerivWithinAt F (g l s) (Icc l u) s) ∧
    (∀ᵐ s ∂volume.restrict (Ioc l u), f s = g l s)

def Chain {V : Type} (p : Trial V) (F f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  IntervalIntegrable f volume a b →
    (∀ l u, p.IsCell l u → a ≤ l → u ≤ b → CellHyp F f g l u) →
      F b - F a = ∫ s in a..b, f s

theorem cell_integral (F f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) {l u : ℝ} (hlu : l < u)
    (hint : IntervalIntegrable f volume l u) (hcell : CellHyp F f g l u) :
    F u - F l = ∫ s in l..u, f s := by
  obtain ⟨hd, hae⟩ := hcell
  have hcont : ContinuousOn F (Icc l u) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo l u, HasDerivWithinAt F (g l x) (Ioi x) x := by
    intro x hx
    have hnhds : Icc l u ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    exact ((hd x (Ioo_subset_Icc_self hx)).hasDerivAt hnhds).hasDerivWithinAt
  have hfI : IntegrableOn f (Ioc l u) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlu.le).1 hint
  have hgint : IntervalIntegrable (g l) volume l u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlu.le).2 (hfI.congr_fun_ae hae)
  have hae' : ∀ᵐ s ∂volume, s ∈ Ioc l u → f s = g l s :=
    (ae_restrict_iff' measurableSet_Ioc).1 hae
  calc F u - F l = ∫ s in l..u, g l s :=
        (integral_eq_sub_of_hasDeriv_right_of_le hlu.le hcont hderiv hgint).symm
    _ = ∫ s in l..u, f s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hae'] with s hs
        rw [uIoc_of_le hlu.le]
        exact fun h ↦ (hs h).symm

theorem chain_concat {V : Type} (p : Trial V) (F f : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    {l s u : ℝ} (hls : l ≤ s) (hsu : s ≤ u)
    (hL : Chain p F f g l s) (hU : Chain p F f g s u) : Chain p F f g l u := by
  intro hint hc
  have hI_ls : IntervalIntegrable f volume l s :=
    hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hls hsu))
  have hI_su : IntervalIntegrable f volume s u :=
    hint.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hls hsu) right_mem_uIcc)
  have hc_ls : ∀ l' u', p.IsCell l' u' → l ≤ l' → u' ≤ s → CellHyp F f g l' u' :=
    fun l' u' h h1 h2 ↦ hc l' u' h h1 (h2.trans hsu)
  have hc_su : ∀ l' u', p.IsCell l' u' → s ≤ l' → u' ≤ u → CellHyp F f g l' u' :=
    fun l' u' h h1 h2 ↦ hc l' u' h (hls.trans h1) h2
  have hL' := hL hI_ls hc_ls
  have hU' := hU hI_su hc_su
  rw [← integral_add_adjacent_intervals hI_ls hI_su, ← hL', ← hU']
  ring

theorem main : SpinGlass.BP.GC.IntegrateAcrossCells := by
  intro hGC V p q hq r hr F f g hint hcells
  refine hGC V p (fun a b ↦ Chain p F f g a b) ?_ ?_ ?_ q hq r hr hint hcells
  ·
    intro a _ _ _
    rw [integral_same, sub_self]
  ·
    intro l u hcell hint' hc'
    exact cell_integral F f g hcell.2.1 hint' (hc' l u hcell le_rfl le_rfl)
  ·
    intro l s u _ hs hu hL hU
    exact chain_concat p F f g hs.1 hu.1 hL hU

end SpinGlass.W.GC017
