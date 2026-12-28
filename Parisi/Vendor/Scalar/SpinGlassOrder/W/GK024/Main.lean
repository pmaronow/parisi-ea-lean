-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK024

open Filter MeasureTheory ProbabilityTheory Set
open SpinGlass.BP.GK
open scoped BigOperators Classical ContDiff ENNReal NNReal Topology

lemma finiteGridValue_cons_cons {V : Type} [Fintype V] (b : Bond V → ℝ) (c : ℝ)
    (ν : OrderParameter) (q r : ℝ) (levels : List ℝ) :
    finiteGridValue b c ν (q :: r :: levels) =
      heatTilt (cumulative ν q) (c * (r - q)) (finiteGridValue b c ν (r :: levels)) := by
  funext x
  rfl

lemma tiltedStepLaw_eq_weightedHeatLaw {V : Type} [Fintype V] (b : Bond V → ℝ) (c : ℝ)
    (ν : OrderParameter) (q r : ℝ) (tail : List ℝ) (x : V → ℝ) :
    SpinGlass.BP.GRID0.tiltedStepLaw b c ν q r tail x =
      weightedHeatLaw (cumulative ν q) (c * (r - q)) x
        (finiteGridValue b c ν (q :: r :: tail) x) (finiteGridValue b c ν (r :: tail)) := by
  rfl

lemma finiteGridValue_lipschitz_field {V : Type} [Fintype V] (c : ℝ) (ν : OrderParameter)
    (levels : List ℝ) (hL : GridValueLipschitz V c ν levels) (b : Bond V → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (finiteGridValue b c ν levels) := by
  have hjoint := hL.1
  have hembed := (LipschitzWith.const b).prodMk (LipschitzWith.id (α := V → ℝ))
  exact ⟨_, hjoint.comp hembed⟩

theorem main : SpinGlass.BP.GK.GridStepInsertion := by
  intro hExp hConv hContr hVal hKer V _ c ν hc hLip
  unfold EqualTiltGridStepInsertion
  intro b l m u tail hlm hmu hcum
  have hl0 : 0 ≤ cumulative ν l := ENNReal.toReal_nonneg
  have hρ1 : 0 ≤ c * (m - l) := mul_nonneg hc (sub_nonneg.2 hlm)
  have hσ : 0 ≤ c * (u - m) := mul_nonneg hc (sub_nonneg.2 hmu)
  have hsum : c * (m - l) + c * (u - m) = c * (u - l) := by ring
  obtain ⟨L, hF⟩ := finiteGridValue_lipschitz_field c ν (u :: tail) (hLip (u :: tail)) b

  have hstep : finiteGridValue b c ν (m :: u :: tail) =
      heatTilt (cumulative ν l) (c * (u - m)) (finiteGridValue b c ν (u :: tail)) := by
    rw [finiteGridValue_cons_cons, hcum]

  have hV : finiteGridValue b c ν (l :: m :: u :: tail) =
      finiteGridValue b c ν (l :: u :: tail) := by
    have hcomp : heatTilt (cumulative ν l) (c * (m - l))
        (heatTilt (cumulative ν l) (c * (u - m)) (finiteGridValue b c ν (u :: tail))) =
        heatTilt (cumulative ν l) (c * (m - l) + c * (u - m))
          (finiteGridValue b c ν (u :: tail)) :=
      funext fun y ↦ hVal hExp hConv V (cumulative ν l) (c * (m - l)) (c * (u - m))
        hl0 hρ1 hσ _ L hF y
    rw [hsum] at hcomp
    rw [finiteGridValue_cons_cons b c ν l m (u :: tail), hstep,
      finiteGridValue_cons_cons b c ν l u tail]
    exact hcomp
  refine ⟨hV, fun x ↦ ?_⟩

  have hmidLaw : SpinGlass.BP.GRID0.tiltedStepLaw b c ν m u tail =
      fun y ↦ weightedHeatLaw (cumulative ν l) (c * (u - m)) y
        (heatTilt (cumulative ν l) (c * (u - m)) (finiteGridValue b c ν (u :: tail)) y)
        (finiteGridValue b c ν (u :: tail)) := by
    funext y
    rw [tiltedStepLaw_eq_weightedHeatLaw, hcum, hstep]

  rw [tiltedStepLaw_eq_weightedHeatLaw b c ν l m (u :: tail) x, hmidLaw,
    tiltedStepLaw_eq_weightedHeatLaw b c ν l u tail x, hV, hstep]
  have key := hKer hExp hConv hContr V (cumulative ν l) (c * (m - l)) (c * (u - m)) hl0 hρ1 hσ
    (finiteGridValue b c ν (u :: tail)) L hF x (finiteGridValue b c ν (l :: u :: tail) x)
  rw [hsum] at key
  exact key

end SpinGlass.W.GK024
