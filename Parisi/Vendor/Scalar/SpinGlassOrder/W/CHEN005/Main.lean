-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.CHEN.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT002.Main
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT005.Main

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.CHEN005

open MeasureTheory ProbabilityTheory Set
open SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.WIT SpinGlass.BP.CHEN
open scoped NNReal

noncomputable section

private theorem gridHeat_unit (d : ℝ) (F : ℝ → ℝ) (x : Unit → ℝ) :
    gridHeat d (fun y : Unit → ℝ => F (y ())) x =
      ∫ z, F (x () + Real.sqrt d * z) ∂standardNormal := by
  let e : (Unit → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Unit => ℝ)
  have hpres : MeasurePreserving e (standardGaussianVector Unit) standardNormal := by
    simpa [e, standardGaussianVector, standardNormal] using
      (measurePreserving_piUnique (fun _ : Unit => standardNormal))
  have h := hpres.integral_comp' (fun z : ℝ => F (x () + Real.sqrt d * z))
  change (∫ z : Unit → ℝ, F (x () + Real.sqrt d * z ())
      ∂standardGaussianVector Unit) =
    ∫ z : ℝ, F (x () + Real.sqrt d * z) ∂standardNormal
  calc
    _ = ∫ z : Unit → ℝ, F (x () + Real.sqrt d * e z)
        ∂standardGaussianVector Unit := by
          congr 1
    _ = ∫ z : ℝ, F (x () + Real.sqrt d * z) ∂standardNormal := h

private theorem cumulative_orderDirac_at (q : Icc (0 : ℝ) 1) :
    cumulative (orderDirac q) (q : ℝ) = 1 := by
  simp [cumulative, orderDirac]

theorem main : SpinGlass.BP.CHEN.DiracRightTransition := by
  intro hPot t γ ht q hq s hs b x f hf hfb
  rcases hfb with ⟨C, hC⟩
  let p := diracGridTrial t γ q
  by_cases hqs : q = s
  · subst s
    simp [Trial.transition, Trial.segment, gridHistoryMean, Paper.doobOperator_zero]
  · have hlt : (q : ℝ) < s := lt_of_le_of_ne hs.1 hqs
    let δ : ℝ := t * (s - (q : ℝ))
    let v : ℝ≥0 := Real.toNNReal δ
    let c : ℝ := t * (1 - s) / 2
    let g : ℝ → ℝ := fun z => terminal z + c
    have hδ : 0 ≤ δ := mul_nonneg ht.le (sub_nonneg.mpr (le_of_lt hlt))
    have hv : (v : ℝ) = δ := Real.coe_toNNReal δ hδ
    have hseg : p.segment (q : ℝ) s = [(q : ℝ), s] := by
      unfold Trial.segment
      rw [ite_eq_right (by exact_mod_cast hqs)]
      simp [p, diracGridTrial, not_lt_of_ge q.2.1, not_lt_of_ge hs.2]
    have hcum : cumulative (orderDirac q) (q : ℝ) = 1 :=
      cumulative_orderDirac_at q
    have hpotentials := hPot t γ ht q hq
    have hnext (y : Unit → ℝ) :
        finiteGridValue b t (orderDirac q) (s :: p.tailAt s) y =
          terminal (y ()) + t * (1 - s) / 2 := by
      simpa [p, diracGridTrial, Trial.potential] using hpotentials.2 s hs b y
    have hnext' (y : Unit → ℝ) :
        finiteGridValue b t (orderDirac q) (s :: p.tailAt s) y = g (y ()) := by
      rw [hnext]
    have hheat :
        gridHeat δ (fun y : Unit → ℝ => Real.exp (g (y ()))) x =
          ∫ z, Real.exp (g (x () + Real.sqrt (v : ℝ) * z)) ∂standardNormal := by
      calc
        gridHeat δ (fun y : Unit → ℝ => Real.exp (g (y ()))) x =
            ∫ z, Real.exp (g (x () + Real.sqrt δ * z)) ∂standardNormal :=
          gridHeat_unit δ (fun z => Real.exp (g z)) x
        _ = ∫ z, Real.exp (g (x () + Real.sqrt (v : ℝ) * z)) ∂standardNormal := by
          apply integral_congr_ae
          filter_upwards with z
          rw [← hv]
    have hstd : SpinGlass.scalarGaussianTilt 1 v g (x ()) =
        (1 : ℝ)⁻¹ * Real.log
          (∫ z, Real.exp (1 * g (x () + Real.sqrt (v : ℝ) * z)) ∂standardNormal) := by
      have h := SpinGlass.scalarGaussianTilt_eq_standardNormal 1 v
        (WIT002.lipschitzWith_one_terminal.continuous.add_const c).measurable (x ())
      simpa only [ite_eq_left one_pos] using h
    have hcurrent_tilt :
        finiteGridValue b t (orderDirac q) ((q : ℝ) :: s :: p.tailAt s) x =
          SpinGlass.scalarGaussianTilt 1 v g (x ()) := by
      rw [finiteGridValue, hcum, ite_eq_left one_pos]
      simp_rw [hnext', one_mul]
      rw [hheat]
      have hstd' : SpinGlass.scalarGaussianTilt 1 v g (x ()) =
          (1 : ℝ)⁻¹ * Real.log
            (∫ z, Real.exp (g (x () + Real.sqrt (v : ℝ) * z)) ∂standardNormal) := by
        simpa only [one_mul] using hstd
      rw [← hstd']
    have hcurrent :
        finiteGridValue b t (orderDirac q) ((q : ℝ) :: s :: p.tailAt s) x =
          terminal (x ()) + t * (1 - (q : ℝ)) / 2 := by
      calc
        _ = SpinGlass.scalarGaussianTilt 1 v g (x ()) := hcurrent_tilt
        _ = SpinGlass.scalarGaussianTilt 1 v terminal (x ()) + c := by
          exact congrFun (WIT002.scalarGaussianTilt_add_const
            WIT002.lipschitzWith_one_terminal (by norm_num : (0 : ℝ) ≤ 1) c v) (x ())
        _ = terminal (x ()) + (v : ℝ) / 2 + c := by
          rw [WIT002.scalarGaussianTilt_one_terminal]
        _ = terminal (x ()) + t * (1 - (q : ℝ)) / 2 := by
          rw [hv]
          dsimp [δ, c]
          ring
    have hkernel (y : Unit → ℝ) :
        Real.exp (finiteGridValue b t (orderDirac q) (s :: p.tailAt s) y -
          finiteGridValue b t (orderDirac q) ((q : ℝ) :: s :: p.tailAt s) x) * f (y ()) =
          (Real.exp (-δ / 2) / Real.cosh (x ())) * (Real.cosh (y ()) * f (y ())) := by
      rw [hnext y, hcurrent]
      have hexp : Real.exp (terminal (y ()) - terminal (x ())) =
          (2 * Real.cosh (y ())) / (2 * Real.cosh (x ())) := by
        rw [← WIT005.exp_terminal (y ()), ← WIT005.exp_terminal (x ()), Real.exp_sub]
      rw [show (terminal (y ()) + t * (1 - s) / 2 -
          (terminal (x ()) + t * (1 - (q : ℝ)) / 2)) =
          (terminal (y ()) - terminal (x ())) + (-δ / 2) by
            dsimp [δ]
            ring,
        Real.exp_add, hexp]
      have hcosh : Real.cosh (x ()) ≠ 0 := (Real.cosh_pos _).ne'
      field_simp
    have htransition :
        p.transition b (q : ℝ) s x (fun y => f (y ())) =
          gridHeat δ (fun y : Unit → ℝ =>
            Real.exp (finiteGridValue b t (orderDirac q) (s :: p.tailAt s) y -
              finiteGridValue b t (orderDirac q) ((q : ℝ) :: s :: p.tailAt s) x) *
                f (y ())) x := by
      rw [Trial.transition, hseg]
      simp only [gridHistoryMean, List.nil_append]
      dsimp [p, diracGridTrial]
      unfold tiltedGridStep
      rw [hcum]
      simp only [one_mul]
      rfl
    have hnorm : ∀ y, ‖f y‖ ≤ C := by
      intro y
      simpa [Real.norm_eq_abs] using hC y
    have _hweighted : Integrable (fun y => Real.cosh y * f y) (gaussianReal (x ()) v) :=
      Paper.integrable_cosh_mul_gaussianReal (x ()) v f hf C hnorm
    have hAffine := WIT005.integral_gaussianReal_eq_affine (x ()) v
      (fun y => Real.cosh y * f y) (Real.continuous_cosh.measurable.mul hf)
    calc
      p.transition b (q : ℝ) s x (fun y => f (y ())) =
          gridHeat δ (fun y : Unit → ℝ =>
            Real.exp (finiteGridValue b t (orderDirac q) (s :: p.tailAt s) y -
              finiteGridValue b t (orderDirac q) ((q : ℝ) :: s :: p.tailAt s) x) *
                f (y ())) x := htransition
      _ = ∫ z, (Real.exp (-δ / 2) / Real.cosh (x ())) *
            (Real.cosh (x () + Real.sqrt δ * z) * f (x () + Real.sqrt δ * z))
            ∂standardNormal := by
          have hfun : (fun y : Unit → ℝ =>
              Real.exp (finiteGridValue b t (orderDirac q) (s :: p.tailAt s) y -
                finiteGridValue b t (orderDirac q) ((q : ℝ) :: s :: p.tailAt s) x) *
                  f (y ())) =
              (fun y : Unit → ℝ => Real.exp (-δ / 2) / Real.cosh (x ()) *
                (Real.cosh (y ()) * f (y ()))) := funext hkernel
          rw [hfun]
          exact gridHeat_unit δ
            (fun z => Real.exp (-δ / 2) / Real.cosh (x ()) * (Real.cosh z * f z)) x
      _ = (Real.exp (-δ / 2) / Real.cosh (x ())) *
            ∫ z, Real.cosh (x () + Real.sqrt δ * z) * f (x () + Real.sqrt δ * z)
              ∂standardNormal := by rw [integral_const_mul]
      _ = (Real.exp (-(v : ℝ) / 2) / Real.cosh (x ())) *
            ∫ y, Real.cosh y * f y ∂gaussianReal (x ()) v := by
          have hAffine' :
              (∫ z, Real.cosh (x () + Real.sqrt (v : ℝ) * z) *
                  f (x () + Real.sqrt (v : ℝ) * z) ∂standardNormal) =
                ∫ y, Real.cosh y * f y ∂gaussianReal (x ()) v := by
            simpa [standardNormal] using hAffine.symm
          rw [← hv, hAffine']
      _ = Paper.doobOperator v f (x ()) := rfl

end
end SpinGlass.W.CHEN005

end
