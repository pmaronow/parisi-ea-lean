-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.CHEN.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT006.Main
public import Parisi.Vendor.Scalar.SKMB.Targets.Section4Variance

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.CHEN003

open MeasureTheory
open SpinGlass.BP.CHEN
open SpinGlass.BP.WIT
open SpinGlass.BP.GRID0 (Trial coordinatePartial fieldHessian)

noncomputable section

private theorem measurable_tanh : Measurable Real.tanh :=
  (continuous_iff_continuousAt.mpr fun x => (Paper.hasDerivAt_tanh x).continuousAt).measurable

private theorem measurable_sech_sq : Measurable (fun x : ℝ => Paper.sech x ^ 2) :=
  (continuous_iff_continuousAt.mpr fun x => (Paper.hasDerivAt_sech_sq x).continuousAt).measurable

private def updateUnit (x : Unit → ℝ) (r : ℝ) : Unit → ℝ :=
  @Function.update Unit (fun _ => ℝ)
    (fun a b => Classical.propDecidable (a = b)) x () r

private theorem hasDerivAt_heat_terminal (v x : ℝ) :
    HasDerivAt (fun y => scalarGaussianHeat terminal v y)
      (scalarGaussianHeat Real.tanh v x) x := by
  simpa only [scalarGaussianHeat, SpinGlass.BP.WIT.terminal, standardNormal] using
    SKMB.SpinGlass.Targets.hasDerivAt_integral_gaussian_shift_bounded
      SpinGlass.W.WIT006.terminal_hasLinearGrowth
      SpinGlass.W.WIT006.terminal_measurable measurable_tanh
      (fun y => SpinGlass.W.WIT006.terminal_hasDerivAt y)
      (fun y => (Real.abs_tanh_lt_one y).le) v x

private theorem tanh_hasLinearGrowth : SKMB.SpinGlass.HasLinearGrowth Real.tanh := by
  refine ⟨1, 0, by norm_num, le_rfl, fun x => ?_⟩
  have h := (Real.abs_tanh_lt_one x).le
  simpa using h

private theorem hasDerivAt_heat_tanh (v x : ℝ) :
    HasDerivAt (fun y => scalarGaussianHeat Real.tanh v y)
      (scalarGaussianHeat (fun z => Paper.sech z ^ 2) v x) x := by
  simpa only [scalarGaussianHeat, standardNormal] using
    SKMB.SpinGlass.Targets.hasDerivAt_integral_gaussian_shift_bounded
      tanh_hasLinearGrowth measurable_tanh measurable_sech_sq
      (fun y => Paper.hasDerivAt_tanh y)
      (fun y => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact Paper.sech_sq_le_one y) v x

private theorem left_magnetization_formula (p : Trial Unit) (b : Bond Unit → ℝ)
    {t : ℝ} {q s : ℝ} (hpot :
      ∀ (b : Bond Unit → ℝ) (x : Unit → ℝ),
        p.potential b s x =
          scalarGaussianHeat terminal (t * (q - s)) (x ()) + t * (1 - q) / 2)
    (x : Unit → ℝ) :
    coordinatePartial (p.potential b s) x () =
      scalarGaussianHeat Real.tanh (t * (q - s)) (x ()) := by
  classical
  unfold coordinatePartial
  let v := t * (q - s)
  have hfun :
      (fun r : ℝ => p.potential b s (updateUnit x r)) =
        fun r => scalarGaussianHeat terminal v r + t * (1 - q) / 2 := by
    funext r
    rw [hpot b (updateUnit x r)]
    simp [v, updateUnit]
  have hD := (hasDerivAt_heat_terminal v (x ())).add_const (t * (1 - q) / 2)
  exact (hD.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r => congrFun hfun r)).deriv

private theorem right_magnetization_formula (p : Trial Unit) (b : Bond Unit → ℝ)
    {s c : ℝ} (hpot :
      ∀ (b : Bond Unit → ℝ) (x : Unit → ℝ),
        p.potential b s x = terminal (x ()) + c)
    (x : Unit → ℝ) :
    coordinatePartial (p.potential b s) x () = Real.tanh (x ()) := by
  classical
  unfold coordinatePartial
  have hfun :
      (fun r : ℝ => p.potential b s (updateUnit x r)) =
        fun r => terminal r + c := by
    funext r
    rw [hpot b (updateUnit x r)]
    simp [updateUnit]
  have hD := (SpinGlass.W.WIT006.terminal_hasDerivAt (x ())).add_const c
  exact (hD.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r => congrFun hfun r)).deriv

theorem main : SpinGlass.BP.CHEN.DiracSpatialDerivatives := by
  classical
  intro hCells t γ ht q hq
  let p := diracGridTrial t γ q
  obtain ⟨hLeftPotential, hRightPotential⟩ := hCells t γ ht q hq
  refine ⟨?_, ?_, ?_⟩
  · intro b x
    have hpot : ∀ (b : Bond Unit → ℝ) (x : Unit → ℝ),
        p.potential b (q : ℝ) x =
          scalarGaussianHeat terminal (t * ((q : ℝ) - (q : ℝ))) (x ()) +
            t * (1 - (q : ℝ)) / 2 := by
      intro b x
      simpa [p] using hLeftPotential (q : ℝ) ⟨q.property.1, le_rfl⟩ b x
    have hm := left_magnetization_formula p b hpot x
    change coordinatePartial (p.potential b (q : ℝ)) x () = _
    rw [hm]
    simp [scalarGaussianHeat_zero]
  · intro s hs b x
    have hpot : ∀ (b : Bond Unit → ℝ) (x : Unit → ℝ),
        p.potential b s x =
          scalarGaussianHeat terminal (t * ((q : ℝ) - s)) (x ()) +
            t * (1 - (q : ℝ)) / 2 := by
      intro b x
      simpa [p] using hLeftPotential s hs b x
    have hmag : ∀ y : Unit → ℝ,
        coordinatePartial (p.potential b s) y () =
          scalarGaussianHeat Real.tanh (t * ((q : ℝ) - s)) (y ()) := by
      intro y
      exact left_magnetization_formula p b hpot y
    change fieldHessian (p.potential b s) x () () = _
    change coordinatePartial (fun y => coordinatePartial (p.potential b s) y ()) x () = _
    change deriv (fun r : ℝ =>
      coordinatePartial (p.potential b s) (updateUnit x r) ()) (x ()) = _
    have hfun :
        (fun r : ℝ => coordinatePartial (p.potential b s) (updateUnit x r) ()) =
          fun r => scalarGaussianHeat Real.tanh (t * ((q : ℝ) - s)) r := by
      funext r
      rw [hmag (updateUnit x r)]
      simp [updateUnit]
    have hD := hasDerivAt_heat_tanh (t * ((q : ℝ) - s)) (x ())
    exact (hD.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => congrFun hfun r)).deriv
  · intro s hs b x
    have hpot : ∀ (b : Bond Unit → ℝ) (x : Unit → ℝ),
        p.potential b s x = terminal (x ()) + t * (1 - s) / 2 := by
      intro b x
      simpa [p] using hRightPotential s hs b x
    have hmag : ∀ y : Unit → ℝ,
        coordinatePartial (p.potential b s) y () = Real.tanh (y ()) := by
      intro y
      exact right_magnetization_formula p b (c := t * (1 - s) / 2) hpot y
    change fieldHessian (p.potential b s) x () () = _
    change coordinatePartial (fun y => coordinatePartial (p.potential b s) y ()) x () = _
    change deriv (fun r : ℝ =>
      coordinatePartial (p.potential b s) (updateUnit x r) ()) (x ()) = _
    have hfun :
        (fun r : ℝ => coordinatePartial (p.potential b s) (updateUnit x r) ()) =
          fun r => Real.tanh r := by
      funext r
      rw [hmag (updateUnit x r)]
      simp [updateUnit]
    have hD := Paper.hasDerivAt_tanh (x ())
    exact (hD.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => congrFun hfun r)).deriv

end
end SpinGlass.W.CHEN003
