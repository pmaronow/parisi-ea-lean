-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGaussianSemigroup

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC002

open MeasureTheory Set
open SpinGlass.BP.GRID0

theorem cumulative_monotone (η : OrderParameter) : Monotone (cumulative η) := by
  intro q r hqr
  unfold cumulative
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono fun x hx ↦ (show (x : ℝ) ≤ q from hx).trans hqr

theorem cumulative_mem_Icc (η : OrderParameter) (q : ℝ) : cumulative η q ∈ Icc (0 : ℝ) 1 := by
  unfold cumulative
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h : ((η : Measure (Icc (0 : ℝ) 1)) {x | (x : ℝ) ≤ q}) ≤ 1 := prob_le_one
  have h2 := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 h
  simpa using h2

theorem cumulative_const_on_cell {V : Type} (p : Trial V) (hp : IsTrialGrid p.law p.levels)
    (l u : ℝ) (hcell : p.IsCell l u) :
    ∀ s ∈ Ico l u, cumulative p.law s = cumulative p.law l := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h]
  · have hsu : s < u := hs.2
    apply SpinGlass.cumulative_eq_of_no_mass_between p.law l s h.le

    have hae : (p.law : Measure (Icc (0 : ℝ) 1)) {x | ¬ ((x : ℝ) ∈ p.levels)} = 0 :=
      ae_iff.1 hp.2.2.2
    refine measure_mono_null (fun x hx ↦ ?_) hae
    show ¬ ((x : ℝ) ∈ p.levels)
    intro hmem
    obtain ⟨hlx, hxs⟩ := hx
    exact hcell.2.2.2 (x : ℝ) hmem ⟨hlx, hxs.trans_lt hsu⟩

theorem main : SpinGlass.BP.GC.CumulativeOnCells := by
  intro V _ p hp
  refine ⟨cumulative_monotone p.law, fun s ↦ cumulative_mem_Icc p.law s, ?_⟩
  intro l u hcell s hs
  exact cumulative_const_on_cell p hp.2.2 l u hcell s hs

end SpinGlass.W.GC002
