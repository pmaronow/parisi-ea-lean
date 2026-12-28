module
public import Parisi.TaylorExpansion.Statements.Jets
import Mathlib.Tactic.Ring

public section
noncomputable section
namespace Parisi
open Spatial Set

theorem tayJOrders_of_rows
    (rowLabels : TayJRowLabelsStatement) (rowMass : TayJRowMassStatement)
    (rowValue : TayJRowValueStatement) (pushLabels : TayJPushLabelsStatement)
    (pushMass : TayJPushMassStatement) (pushValue : TayJPushValueStatement) :
    TayJOrdersStatement := by
  intro t ht j
  induction j with
  | zero =>
    intro n _
    refine ⟨?_, ?_, ?_⟩
    · simp [tayJOrders, tayJShape]
    · simp [tayJOrders, mass, tayJPrice]
    · intro d L x s σ
      simp [tayJOrders, tayPoly, evalList, tayWord, tayJPower]
  | succ j ih =>
    intro n hn
    obtain ⟨hl, hm, hv⟩ := ih (n+2) (by omega)
    rw [tayJOrders]
    refine ⟨pushLabels j n _ _ (rowLabels t n) hl, ?_, ?_⟩
    · rw [pushMass, rowMass t ht n hn, hm, tayJPrice]
    · intro d L x s σ
      rw [pushValue, rowValue, hv, tayJPower]

theorem tayJList_of_orders (orders : TayJOrdersStatement)
    (joinLabels : TayJJoinLabelsStatement) (joinMass : TayJJoinMassStatement)
    (joinValue : TayJJoinValueStatement) (envelope : TayJEnvelopeStatement)
    (productBound : TayJProductBoundStatement) (priceSum : TayJPriceSumStatement) :
    TayJListStatement := by
  intro t ht
  obtain ⟨hC, hH⟩ := envelope t ht
  refine ⟨tayJC t, hC, ?_⟩
  intro m n hm hn
  let V := fun j => tayJOrders t j n
  have shape : ∀ j, tayJShape j (n+2*j) (V j) := fun j => (orders t ht j n hn).1
  refine ⟨tayJJoin m V, ⟨?_, joinLabels n m V shape⟩, ?_⟩
  · obtain ⟨hsize, hstep⟩ := hH m n hm hn
    have hnonneg : 0 ≤ tayJH t n m := le_trans (Nat.cast_nonneg _) hsize
    have hprod := productBound t (tayJH t n m) (n+4*m) ht hnonneg hstep
    rw [joinMass]
    apply priceSum (tayJC t) m n (fun j => mass (V j)) hm hsize
    intro j hj
    exact (orders t ht j n hn).2.1.le.trans (hprod j n (by omega))
  · intro d L x s σ
    rw [joinValue]
    exact Finset.sum_congr rfl fun l _ =>
      congrArg (fun a : ℝ => a / (l+1).factorial) ((orders t ht (l+1) n hn).2.2 d L x s σ)

theorem tayJDerivatives_of_steps (scoreFirst : TayJScoreFirstStatement)
    (derivStep : TayJDerivStepStatement) (scaleStep : TayJScaleStepStatement) :
    TayJDerivativesStatement := by
  intro p d L c hc hlin i B x s hs j
  induction j with
  | zero =>
    intro n U hn hU
    have hzero := ((hc i B x s hs).1 n U hn hU).2.2.1
    simpa only [tayJPower, mul_one, Nat.mul_zero, Nat.add_zero, iteratedDerivWithin_zero]
      using And.intro hU hzero
  | succ j ih =>
    intro n U hn hU
    obtain ⟨hf, hv⟩ := ih (n+2) _ (by omega) (scoreFirst d L n x s U hU)
    obtain ⟨hfirst, hscale⟩ := scaleStep p d L hlin i B x s n j U hf
    refine ⟨hfirst, ?_⟩
    rw [derivStep p d L c hc i B x s hs n U hn hU j, hv]
    exact hscale

theorem tayJPolynomial_of_derivatives (orders : TayJDerivativesStatement)
    (linearity : TayJMeanSumStatement) : TayJPolynomialStatement := by
  intro p d L c hc hlin m n W hm hn hw i B x s hs U hU
  have h := fun j => orders p d L c hc hlin i B x s hs j n U hn hU
  refine Eq.trans ?_ (linearity p d L hlin i B x s m n W hm hw U (fun j => (h j).1))
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (fun a : ℝ => a / j.factorial) (h j).2

theorem tayJTail_of_series (series : TayJSeriesStatement) : TayJTailStatement := by
  intro p d L q i B hpin m n x s hn hs U hU
  have h := hpin n U hn hU x s hs
  have hzero := (h 0 (left_mem_Icc.mpr zero_le_one)).2.2.1
  have hone := (h 1 (right_mem_Icc.mpr zero_le_one)).2.2.1 0
  refine series m (bin n) (along p i B x s U)
    (fun k => along p i ∅ x s (fun σ => hits n k B σ * U σ)) ?_ hzero
  simpa only [iteratedDerivWithin_zero] using hone

theorem tayJEndpoint_of_polynomial (poly : TayJPolynomialStatement)
    (subtract : TayJSubtractStatement) (tail : TayJTailStatement) :
    TayJEndpointStatement := by
  intro p m n W hm hn hw d L c q hc hpin hlin i x s hs U hU
  have hstep (B : Finset (Torus d L)) (hx : x ∉ B) (hy : x+s ∉ B) :
      along p i B x s U 1 - tayJJet m (along p i B x s U) = tayStep p i B W x s U := by
    have hend := ((hc i B x s hs).1 n U hn hU).2.2.2 hx hy
    rw [hend, poly p d L c hc hlin m n W hm hn hw i B x s hs U hU,
      tayStep, subtract p d L hlin i B x s n U hU]
    ring
  refine ⟨hstep ∅ (Finset.notMem_empty _) (Finset.notMem_empty _), ?_⟩
  intro B hx hy
  rw [← hstep B hx hy]
  exact tail p d L q i B (hpin i B) m n x s hn hs U hU

theorem tayJets_of_list (list : TayJListStatement) (endpoint : TayJEndpointStatement) :
    TayJetsStatement := by
  intro p
  obtain ⟨C, hC, hw⟩ := list p.t p.ht
  refine ⟨C, hC, ?_⟩
  intro m n hm hn
  obtain ⟨W, hOK, hrep⟩ := hw m n hm hn
  exact ⟨W, hOK, endpoint p m n W hm hn hrep⟩

theorem tayJets_of_leaves
    (rowLabels : TayJRowLabelsStatement) (rowMass : TayJRowMassStatement)
    (rowValue : TayJRowValueStatement) (pushLabels : TayJPushLabelsStatement)
    (pushMass : TayJPushMassStatement) (pushValue : TayJPushValueStatement)
    (joinLabels : TayJJoinLabelsStatement) (joinMass : TayJJoinMassStatement)
    (joinValue : TayJJoinValueStatement) (envelope : TayJEnvelopeStatement)
    (productBound : TayJProductBoundStatement) (priceSum : TayJPriceSumStatement)
    (scoreFirst : TayJScoreFirstStatement) (derivStep : TayJDerivStepStatement)
    (scaleStep : TayJScaleStepStatement) (linearity : TayJMeanSumStatement)
    (subtract : TayJSubtractStatement) (series : TayJSeriesStatement) : TayJetsStatement :=
  tayJets_of_list
    (tayJList_of_orders (tayJOrders_of_rows rowLabels rowMass rowValue pushLabels pushMass pushValue)
      joinLabels joinMass joinValue envelope productBound priceSum)
    (tayJEndpoint_of_polynomial
      (tayJPolynomial_of_derivatives (tayJDerivatives_of_steps scoreFirst derivStep scaleStep)
        linearity)
      subtract (tayJTail_of_series series))

end Parisi
