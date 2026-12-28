-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

set_option autoImplicit false

@[expose] public section

namespace ColeHopfFoundation
open _root_.MeasureTheory

open MeasureTheory Filter Topology

theorem measurable_deriv_param {X : Type*} [MeasurableSpace X] {Φ : ℝ → X → ℝ} {D : X → ℝ}
    {v₀ : ℝ} (hm : ∀ v, Measurable (Φ v)) (hd : ∀ x, HasDerivAt (fun v => Φ v x) (D x) v₀) :
    Measurable D := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall fun n => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, one_div, inv_eq_zero]
    positivity
  have hseq : ∀ x, Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (Φ (v₀ + 1 / ((n : ℝ) + 1)) x - Φ v₀ x))
      atTop (𝓝 (D x)) := by
    intro x
    have h1 := ((hd x).tendsto_slope_zero).comp h0
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, smul_eq_mul, one_div, inv_inv]
  exact measurable_of_tendsto_metrizable (fun n => ((hm _).sub (hm _)).const_mul _)
    (tendsto_pi_nhds.2 hseq)

end ColeHopfFoundation
