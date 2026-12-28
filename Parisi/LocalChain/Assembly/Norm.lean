module
public import Parisi.LocalChain.Statements.Norm
public import Parisi.LocalChain.Statements.Forms
public import Parisi.Spatial.Interface

public section
noncomputable section
open Filter
namespace Parisi
open Spatial Contracts

theorem LCNormOpMul_of_action (actMul : LCNormActMulStatement) : LCNormOpMulStatement := by
  intro d L A B a b hA hB
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [actMul A B v, mul_pow, mul_assoc]
  exact (hA.2 _).trans (mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg _))

theorem LCNormRowMul_of_dual (actMul : LCNormActMulStatement) (dual : LCNormDualStatement) :
    LCNormRowMulStatement := by
  intro d L A B a b hA hB
  refine ⟨mul_nonneg hA.1 hB.1, fun x => ?_⟩
  let v := mul A B x
  apply dual (A x) v (act B v) a b (hA.2 x) (hB.2 v)
  have hv : act (mul A B) v x = act A (act B v) x := congrFun (actMul A B v) x
  change (∑ y, v y ^ 2) = _
  simp only [sq]
  exact hv

theorem LCNormShiftOp_of_square (action : LCNormShiftActStatement)
    (square : LCNormShiftSquareStatement) : LCNormShiftOpStatement := by
  intro d L A a c hA hc hca
  refine ⟨mul_nonneg zero_le_two hA.1, fun v => ?_⟩
  have hv : 0 ≤ sizeSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc2 := (sq_le_sq₀ hc hA.1).2 hca
  rw [action]
  have h := square (act A v) v c (a^2 * sizeSq v) (hA.2 v) (mul_le_mul_of_nonneg_right hc2 hv)
  rw [mul_pow, mul_assoc, show (2:ℝ)^2 = 4 by norm_num]
  exact h

theorem LCNormShiftRow_of_square (ident : LCNormIdentityStatement)
    (square : LCNormShiftSquareStatement) (scalar : LCNormRowScalarStatement) :
    LCNormShiftRowStatement := by
  intro d L A c q hq hq1 hc hcq hA
  obtain ⟨hc2, hs⟩ := scalar d c hq hq1 hc hcq
  refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
  have hAx := hA.2 x
  rw [Real.sq_sqrt hq.le] at hAx
  have hi : sizeSq (identity d L x) ≤ 1 := by
    simpa only [one_pow] using (ident d L).2.2 x
  have hci : c^2 * sizeSq (identity d L x) ≤ q :=
    (mul_le_mul_of_nonneg_left hi (sq_nonneg c)).trans (by rw [mul_one]; exact hc2)
  exact (square _ _ _ _ hAx hci).trans_eq hs

theorem LCNormRange_of_leaves (h : LCNormLeavesStatement) (tp : TorusProfileStatement) :
    LCNormRangeStatement := by
  intro d L s
  obtain ⟨_, _, _, _, _, _, _, scalar, rows, entries, _⟩ := h
  have ht := tp ⟨1, 1, one_pos, one_pos⟩ d L
  obtain ⟨_, hq1, hc, hcq⟩ := scalar s
  exact ⟨rows s ht.1.2.1 (fun x => (ht.2.2.1 x).1) hc (hcq.trans hq1) 0,
    entries s ht.1.2.2 hc hcq 0⟩

theorem LCNormFactor_of_projection (rowMul : LCNormRowMulStatement)
    (op : LCNormShiftOpStatement) (rowShift : LCNormShiftRowStatement)
    (scalar : LCNormKScalarStatement) (rows : LCNormUSumStatement)
    (removed : LCNormRemovedStatement) : LCNormFactorStatement := by
  intro d L spec valid hsum hsq s
  obtain ⟨⟨hη, _⟩, _, _, projP, projQ, _, _, _, opK, opKQ, rowP, _⟩ := spec
  obtain ⟨hq, hq1, hc, hcq⟩ := scalar s
  have rowK : RowBound (torusK d L) (Real.sqrt (1 / (2 * (d.val : ℝ)))) := by
    refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
    rw [Real.sq_sqrt hq.le]
    exact (hsq x).le
  refine ⟨op (mul (torusK d L) (low d L)) _ _ opKQ hc (hcq.trans hη), rowShift (mul (torusK d L) (low d L)) _ hq hq1 hc hcq ?_, ?_,
    rows s valid.2.1 hsum hc (hcq.trans hq1)⟩
  · simpa only [mul_one] using rowMul _ _ _ _ rowK projQ.2.2.1
  · rw [removed s projP.2.2.2.2.2]
    simpa only [mul_one] using rowMul _ _ _ _ rowP opK

theorem LCNormEmpty_of_identity (ident : LCNormIdentityStatement) : LCNormEmptyStatement := by
  intro d L
  refine ⟨?_, (ident d L).2, fun x y => ?_⟩
  · simpa only [pow_zero] using (ident d L).1
  · simp

theorem LCNormDiagStep_of_scale (opMul : LCNormOpMulStatement) (op : LCNormDiagOpStatement)
    (diagMul : LCNormDiagMulStatement) (scale : LCNormScaledRowStatement) :
    LCNormDiagStepStatement := by
  intro d L j A B v hv pair
  refine ⟨?_, scale v A _ _ hv (diagMul v A) pair.2.1, fun x y => ?_⟩
  · simpa only [one_mul] using opMul _ _ _ _ (op v hv) pair.1
  · rw [diagMul, diagMul, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hv x) (abs_nonneg _)).trans
      (by rw [one_mul]; exact pair.2.2 x y)

theorem LCNormErrorStep_of_telescope (rowMul : LCNormRowMulStatement)
    (entry : LCNormEntryStatement) (transport : LCNormTransportStatement)
    (telescope : LCNormTelescopeStatement) (contract : LCNormContractStatement)
    (scalar : LCNormErrorScalarStatement) : LCNormErrorStepStatement := by
  intro d L j A B s hη hη' fac pair x y
  have small := contract A j hη hη' pair.1
  have defect := rowMul _ _ _ _ fac.2.2.1 small
  rw [mul_one] at defect
  obtain ⟨hE, step, _⟩ := scalar j _ (Real.sqrt_nonneg (rho d L))
  have tail := transport (convolve s true) (A - B) _ fac.2.2.2 hE pair.2.2 x y
  exact (telescope _ _ _ _ x y).trans
    ((add_le_add (entry _ _ defect x y) tail).trans_eq step)

theorem LCNormConvStep_of_error (opMul : LCNormOpMulStatement) (rowMul : LCNormRowMulStatement)
    (error : LCNormErrorStepStatement) : LCNormConvStepStatement := by
  intro d L j A B s hη hη' fac pair
  refine ⟨?_, ?_, error j A B s hη hη' fac pair⟩
  · rw [pow_succ']
    exact opMul _ _ _ _ fac.1 pair.1
  · simpa only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] using
      rowMul _ _ _ _ fac.2.1 pair.1

theorem LCNormInduction_of_steps (empty : LCNormEmptyStatement)
    (diagStep : LCNormDiagStepStatement) (convStep : LCNormConvStepStatement)
    (val : LCFormBoundStatement) : LCNormInductionStatement := by
  intro d L hη hη' factors J r n R
  induction J with
  | nil =>
      intro _ _
      exact empty d L
  | cons f J ih =>
      intro ok σ
      have tail : chainOK J r n R := fun C hC => ok C (List.mem_cons_of_mem f hC)
      have hJ := ih tail σ
      cases f with
      | mult C =>
          have hc := (ok C List.mem_cons_self).1
          have hv : ∀ x, |C.value σ x| ≤ 1 := fun x => (val C n R hc.1 σ x).trans hc.2
          have hl : len (Factor.mult C :: J) = len J := by simp [len]
          rw [hl]
          exact diagStep _ _ _ _ hv hJ
      | conv s =>
          have hl : len (Factor.conv s :: J) = len J + 1 := by simp [len, Nat.add_comm]
          rw [hl]
          exact convStep _ _ _ s hη hη' (factors s) hJ

theorem LCNorm_of_induction (spec : TorusSpectrumStatement) (tp : TorusProfileStatement)
    (factor : LCNormFactorStatement) (ind : LCNormInductionStatement)
    (scalar : LCNormErrorScalarStatement) : LCNormStatement := by
  apply Filter.Eventually.mono spec
  intro d hd L J r n R ok
  have ht := tp ⟨1, 1, one_pos, one_pos⟩ d L
  have hf := factor (hd L) ht.1 (fun x => (ht.2.2.1 x).1) (fun x => (ht.2.2.1 x).2.2.1)
  obtain ⟨hη, _, _, _, _, _, _, _, _, opKQ, _⟩ := hd L
  have hpair := ind opKQ.1 hη.2 hf J r n R ok
  exact ⟨fun σ => ⟨(hpair σ).1, (hpair σ).2.1⟩,
    fun σ x y => ((hpair σ).2.2 x y).trans
      (scalar (len J) _ (Real.sqrt_nonneg (rho d L))).2.2⟩

theorem LCNorm_of_leaves (h : LCNormLeavesStatement) (sp : TorusSpectrumStatement)
    (tp : TorusProfileStatement) (val : LCFormBoundStatement) : LCNormStatement := by
  obtain ⟨actMul, diagMul, ident, dual, entry, diagOp, scale, k, rows, _, action, square,
    rowScalar, removed, transport, telescope, contract, scalar⟩ := h
  have opMul : LCNormOpMulStatement := LCNormOpMul_of_action actMul
  have rowMul : LCNormRowMulStatement := LCNormRowMul_of_dual actMul dual
  have op : LCNormShiftOpStatement := LCNormShiftOp_of_square action square
  have rowShift : LCNormShiftRowStatement := LCNormShiftRow_of_square ident square rowScalar
  have factor : LCNormFactorStatement := LCNormFactor_of_projection rowMul op rowShift k rows removed
  have diagStep : LCNormDiagStepStatement := LCNormDiagStep_of_scale opMul diagOp diagMul scale
  have error : LCNormErrorStepStatement := LCNormErrorStep_of_telescope rowMul entry transport telescope contract scalar
  have convStep : LCNormConvStepStatement := LCNormConvStep_of_error opMul rowMul error
  have ind : LCNormInductionStatement := LCNormInduction_of_steps (LCNormEmpty_of_identity ident) diagStep convStep val
  exact LCNorm_of_induction sp tp factor ind scalar

end Parisi
