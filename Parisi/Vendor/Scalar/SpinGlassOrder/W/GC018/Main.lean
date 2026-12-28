-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC018

open SpinGlass.BP.GRID0 SpinGlass.BP.GC MeasureTheory Set

theorem main : SpinGlass.BP.GC.MagnetizationMartingale := by
  intro hK hA hCell hInt V _ p hp hSpatial hGen q hq b x r hr i

  have hKp := hK.2.2 V p hp
  have hzero : ∀ s ∈ Icc q 1, ∀ y : V → ℝ, p.transition b q s y (fun _ ↦ 0) = 0 := by
    intro s hs y
    have hprob := (hKp.1 q hq s hs).2 b y
    rw [(hprob.2 (fun _ ↦ 0) measurable_const ⟨0, fun _ ↦ by simp⟩).2]
    simp

  have hint := hInt hCell V p q hq r hr
    (fun s ↦ p.transition b q s x (fun y ↦ p.magnetization b s y i)) (fun _ ↦ 0)
    (fun _ _ ↦ 0) intervalIntegrable_const (by
      intro l u hcell hql hur
      have hl0 : 0 ≤ l := hcell.1
      have hlu : l < u := hcell.2.1
      have hu1 : u ≤ 1 := hcell.2.2.1
      have hmax : max q l = l := max_eq_right hql
      have hqIco : q ∈ Ico (0 : ℝ) u := ⟨hq.1, lt_of_le_of_lt hql hlu⟩
      have hTest := hSpatial l u hcell b [i] (List.cons_ne_nil i [])
      refine ⟨fun s hs ↦ ?_, ae_of_all _ fun _ ↦ rfl⟩
      have hs1 : s ∈ Icc q 1 := ⟨le_trans hql hs.1, le_trans hs.2 (le_trans hur hr.2)⟩
      have hsIcc : s ∈ Icc (max q l) u := by rw [hmax]; exact hs
      have hD := hKp.2.2.2.2.2.2.2.2.2.2.1 l u hcell q hqIco s hsIcc
        (fun r y ↦ p.magnetization b r y i) (timePartial l u (fun r y ↦ p.magnetization b r y i))
        hTest b x
      have hg : p.generator b (cumulative p.law l) (fun r y ↦ p.magnetization b r y i)
          (timePartial l u (fun r y ↦ p.magnetization b r y i)) s = fun _ ↦ 0 :=
        funext fun y ↦ hGen l u hcell b i s hs y
      rw [hg, hzero s hs1 x] at hD
      rw [hmax] at hD
      exact hD)

  have hFq : p.transition b q q x (fun y ↦ p.magnetization b q y i) =
      p.magnetization b q x i :=
    ((hA hK V p hp q hq q ⟨le_rfl, hq.2⟩).2.2 rfl b x (fun y ↦ p.magnetization b q y i))
  have h0 : p.transition b q r x (fun y ↦ p.magnetization b r y i) -
      p.transition b q q x (fun y ↦ p.magnetization b q y i) = 0 := by
    rw [hint]
    simp
  rw [hFq] at h0
  exact sub_eq_zero.mp h0

end SpinGlass.W.GC018
