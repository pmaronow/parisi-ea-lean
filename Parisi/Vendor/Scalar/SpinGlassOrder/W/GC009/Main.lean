-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC009

open Set MeasureTheory SpinGlass.BP.GC
open scoped ContDiff

theorem main : SpinGlass.BP.GC.StripTimeJets := by
  intro hSJ V _ l u U hlu S hU is r hr x f v
  have hS_ud : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hlu).prod uniqueDiffOn_univ
  have hrS : (r, x) ∈ S := ⟨hr, mem_univ x⟩
  have hn : ((is.length : ℕ) : WithTop ℕ∞) < ∞ := by
    exact_mod_cast WithTop.coe_lt_top _
  have hΦ : DifferentiableOn ℝ (iteratedFDerivWithin ℝ is.length (Function.uncurry U) S) S :=
    hU.differentiableOn_iteratedFDerivWithin hn hS_ud
  have hΦp := (hΦ (r, x) hrS).hasFDerivWithinAt

  have happ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin is.length => ℝ × (V → ℝ)) ℝ
    (v : Fin is.length → ℝ × (V → ℝ))).hasFDerivAt.comp_hasFDerivWithinAt (x := (r, x)) hΦp
  have hline : HasDerivWithinAt (fun s : ℝ => ((s, x) : ℝ × (V → ℝ))) ((1, 0) : ℝ × (V → ℝ))
      (Icc l u) r :=
    (hasDerivWithinAt_id r (Icc l u)).prodMk (hasDerivWithinAt_const r (Icc l u) x)
  have hmaps : MapsTo (fun s : ℝ => ((s, x) : ℝ × (V → ℝ))) (Icc l u) S := fun s hs => ⟨hs, mem_univ x⟩
  have hD := happ.comp_hasDerivWithinAt r hline hmaps
  have hcomp : HasDerivWithinAt
      (fun s : ℝ => iteratedFDerivWithin ℝ is.length (Function.uncurry U) S (s, x) v)
      (iteratedFDerivWithin ℝ (is.length + 1) (Function.uncurry U) S (r, x)
        (Fin.cons (1, 0) v)) (Icc l u) r := by
    have e : iteratedFDerivWithin ℝ (is.length + 1) (Function.uncurry U) S (r, x)
        (Fin.cons (1, 0) v) =
        (fderivWithin ℝ (iteratedFDerivWithin ℝ is.length (Function.uncurry U) S) S (r, x))
          (1, 0) v := by
      rw [iteratedFDerivWithin_succ_apply_left]
      simp
    rw [e]
    exact hD
  have hjet := (hSJ V l u U hlu hU is).2
  exact hcomp.congr (fun s hs => hjet s hs x) (hjet r hr x)

end SpinGlass.W.GC009
