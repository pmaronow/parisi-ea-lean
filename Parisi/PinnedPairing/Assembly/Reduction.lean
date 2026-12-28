module
public import Parisi.PinnedPairing.Statements.Reduction
public import Parisi.PinnedPairing.Assembly.Nodes

public section
namespace Parisi
open Spatial

theorem ppNodeSlots_of_cov (form : ppFormStatement) (shift : ppShiftStatement)
    (action : ppActCovStatement) : ppNodeSlotsStatement := by
  intro d L N S r n k v R geo spec chain ok hs
  have h := action N.chain r (n+k) R _ chain ok.1 (form N.input (n+k) R ok.2.1).1
  intro x σ τ e
  exact congrArg₂ (· * ·) ((shift S r n R geo spec hs).1 x σ τ fun j hj => e j (by omega))
    (h.1 x σ τ e)

theorem ppProjectOrigin_of_odd (mask : ppHitsStatement) (form : ppFormStatement)
    (shift : ppShiftStatement) (action : ppActCovStatement)
    (sign : ppOddActionStatement) (odd : ppOddOriginStatement) :
    ppProjectOriginStatement := by
  intro d L p i B F e r m n v R k aux geo good spec chain highF small ok
  have hS := shift e.shift r n R geo spec ok.2.2.2
  have hy := action e.chain r n R _ chain ok.1 hS
  have ho := sign e.chain r n R _ chain ok.1 hS (highF.1 e.shift r n R ok.2.2.2).1
  have hU : First (n+k) (fun σ => hits n k B σ * F.value σ 0) := by
    intro σ τ eq
    exact congrArg₂ (· * ·) ((mask B n k).2.1 σ τ fun j hj x _ => congrFun (eq j hj) x)
      ((form F n R small).1.1 0 σ τ fun j hj => eq j (by omega))
  have h := odd p i (n+k) r _ (fun σ => applyChain e.chain e.shift.field σ 0)
    aux geo good hU (fun σ τ eq => hy.1 0 σ τ fun j hj => eq j (by omega)) ho
  have h0 : ∀ σ : Config d L, move σ 0 = σ := by
    intro σ
    funext a z
    simp [move]
  simpa only [ppTerm, ppOrd, ppOdd, ppMasked, zero_add, h0, mul_assoc] using h

theorem ppOrdinaryReduction_of_projection (node : ppOrdinaryNodeStatement)
    (project : ppProjectOriginStatement) (pairMean : ppPairMeanStatement)
    (form : ppFormStatement) (shift : ppShiftStatement) (action : ppActCovStatement)
    (slots : ppNodeSlotsStatement) (sym : ppSymmetricStatement) (tr : ppTransposeStatement) :
    ppOrdinaryReductionStatement := by
  intro d L p i B F e r m n v R aux geo good spec chain highF near small ok width
  refine ⟨ok.2.2.1, ?_⟩
  intro k
  obtain ⟨hr, N, hN, he, hl, hv⟩ := node B m n v R k F e r geo near small ok width
  have hs := ppShift_of_le ok.2.2.2 (show R ≤ 4*R+3 by omega)
  refine ⟨N, e.shift, r, hr, hN, hl, hs, ?_⟩
  have hf := (form N.input (n+k) (4*R+3) hN.2.1).1
  have hy := action e.chain r n R _ chain ok.1 (shift e.shift r n R geo spec ok.2.2.2)
  let U : Test d L := fun σ => N.input.value σ 0 * applyChain e.chain e.shift.field σ 0
  have hu : First (n+k) U := fun σ τ eq =>
    congrArg₂ (· * ·) (hf.1 0 σ τ eq) (hy.1 0 σ τ fun j hj => eq j (by omega))
  have h : expect p i ∅ U = 1 * N.eval p i e.shift.field := by
    apply pairMean p i (n+k) U _ 1 aux geo good hu
      (slots N e.shift r n k _ _ geo spec chain hN hs)
    intro σ
    simp only [U, hf.2, hy.2, add_zero, one_mul, he]
    exact tr e.chain σ (sym spec σ) (N.input.value σ) (e.shift.field σ)
  rw [project p i B F e r m n v R k aux geo good spec chain highF small ok, ← hv]
  change |expect p i ∅ U| ≤ _
  rw [h, one_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) one_le_two

theorem ppCrossReduction_of_halving (node : ppCrossNodeStatement)
    (size : ppCrossSizeStatement) (pairMean : ppPairMeanStatement)
    (slots : ppNodeSlotsStatement) (mask : ppHitsStatement) (cov : ppGradCovStatement)
    (lowId : ppLowStatement) (mix : ppMixedActionStatement) : ppCrossReductionStatement := by
  intro d L p i B m v R aux geo good spec chain near hB hm hv
  refine ⟨by omega, ?_⟩
  intro k
  obtain ⟨ha, hr, N, hN, hc, hl, hg⟩ := node B v R k geo near hB hv
  refine ⟨N, ppAxis d L, unit d L, hr, hN, hl, ha, ?_⟩
  have hh := mask B 2 k
  have hf := (size d L geo spec chain).1
  have hu : First (2+k) (fun σ => hits 2 k B σ * ppCross d L σ) := fun σ τ eq =>
    congrArg₂ (· * ·) (hh.2.1 σ τ fun j hj x _ => congrFun (eq j hj) x)
      (hf σ τ fun j hj => eq j (by omega))
  have h : ppTerm p i B 2 (ppCross d L) k = 2 * N.eval p i (ppAxis d L).field := by
    apply pairMean p i (2+k) _ _ 2 aux geo good hu
      (slots N (ppAxis d L) _ 2 k _ _ geo spec chain hN ha)
    intro σ
    obtain ⟨hlo, hhi⟩ := cov d L geo spec
    have he := mix B k hh.2.2.2 (lowId d L chain).2 hlo hhi
    simp only [hc, hg, he, mean, ← Finset.mul_sum, mul_div_assoc]
  rw [h, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem ppTrials_of_reductions (regular : ppOrdinaryReductionStatement)
    (mixed : ppCrossReductionStatement) (size : ppOrdinarySizeStatement)
    (cross : ppCrossSizeStatement) (bound : ppBoundMeanStatement) : ppTrialsStatement := by
  intro d L p i B m n v R aux geo good spec chain highF near hm hv
  constructor
  · intro F e r small ok width
    obtain ⟨hf, hb⟩ := size F e r m n v R geo spec chain small ok
    exact ⟨hf, bound p i n _ aux geo good hf hb,
      regular p i B F e r m n v R aux geo good spec chain highF near small ok width⟩
  · intro sym
    obtain ⟨hf, hb⟩ := cross d L geo spec chain
    exact ⟨hf, bound p i 2 _ aux geo good hf hb,
      mixed p i B m v R aux geo good spec chain near sym hm hv⟩

end Parisi
