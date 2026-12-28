module
public import Parisi.PinSeries.Statements.Expansion
public import Parisi.Spatial.Interface

public section
open MeasureTheory Set
namespace Parisi
open Spatial Contracts

theorem psEPrefix_of_mass (tuple : PsTupleStatement) (support : PsSupportStatement)
    (single : PsESingletonStatement) (mass : PsEMassStatement) : PsEPrefixStatement := by
  intro d L G B ha n U hU
  have h0 : First n (fun σ => hits n 0 B σ * U σ) := (support d L n U hU).2 B 0
  rw [tuple d L n _ h0 G, tuple d L n U hU (pinned G B), Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  have hm := mass d L G (pinned G B) B _ (single d L G B ha) n v
  rw [mul_comm (hits n 0 B (fill n v)), mul_assoc, hm, mul_left_comm]

theorem psEPinned_of_prefix (pre : PsEPrefixStatement) : PsEPinnedStatement := by
  intro d L G B ha n U hU
  change psEval (pinned G B) U = G.toMeasure.real (pinEvent B) ^ (-(n:ℝ)) *
    psEval G (fun σ => hits n 0 B σ * U σ)
  rw [pre d L G B ha n U hU, Real.rpow_neg ha.le, Real.rpow_natCast,
    inv_mul_cancel_left₀ (pow_ne_zero n ha.ne')]

theorem psEFailureLaw_of_blocks (rep : ReplicasStatement) (test : PsTestStatement)
    (support : PsSupportStatement) (fresh : PsEFreshStatement) (blocks : PsEBlocksStatement) :
    PsEFailureLawStatement := by
  intro d L G B n k U hU
  have h0 := (support d L n U hU).2 B 0
  have hr := fresh rep d L G B n k
  exact blocks rep d L G B n k U hU ((test d L _ _ h0).2.2.1 G) hr.1 hr.2

theorem psEPointSeries_of_binomial (pre : PsEPrefixStatement) (failures : PsEFailureLawStatement)
    (series : PsEBinomialStatement) : PsEPointSeriesStatement := by
  intro d L G B ha n U hn hU
  refine (series n _ (psEval (pinned G B) U) hn ha measureReal_le_one).congr_fun ?_
  intro k
  rw [failures d L G B n k U hU, pre d L G B ha n U hU]

theorem psEOrder_of_indicator (test : PsTestStatement) (support : PsSupportStatement)
    (ind : PsEIndicatorStatement) : PsEOrderStatement := by
  intro d L G B n k U hU
  have hk := (support d L n U hU).2 B k
  exact ind d L G B n k U ((test d L n U hU).2.2.1 G) ((test d L _ _ hk).2.2.1 G)

theorem psESeries_of_average (aux : AuxKernelStatement) (env : PsAmbientStatement)
    (support : PsSupportStatement) (order : PsEOrderStatement) (series : PsEPointSeriesStatement)
    (avg : PsEAverageStatement) : PsESeriesStatement := by
  intro p d L i B n U hn hU x s _ θ _
  let K := auxSpin p (swappedProfile x s θ) (amp d L i ∅)
  let V : Test d L := fun σ => |U σ|
  have hV : First n V := (support d L n U hU).1
  have ha := ((aux p d L).2.2.2.2.2.1 (swappedProfile x s θ) (amp d L i ∅) B).2
  have hi := (env d L).2.2 p (swappedProfile x s θ) (amp d L i ∅)
  refine avg (Env d L) (ambient d L) n
    (fun k ω => psEval (K.conditionPlus ∅ ω) (fun σ => hits n k B σ * U σ))
    (fun k ω => psEval (K.conditionPlus ∅ ω) (fun σ => hits n k B σ * V σ))
    (fun ω => psEval (K.conditionPlus B ω) U) (fun ω => psEval (K.conditionPlus B ω) V)
    (fun k => hi ∅ _ _ ((support d L n U hU).2 B k))
    (fun k => hi ∅ _ _ ((support d L n V hV).2 B k))
    (hi B n U hU) (hi B n V hV)
    (fun k ω => (order d L (K.conditionPlus ∅ ω) B n k U hU).1) ?_ ?_
  · intro ω
    rw [show K.conditionPlus ∅ ω = K.realized ω from (env d L).2.1 _]
    exact series d L (K.realized ω) B (ha ω) n U hn hU
  · intro ω
    rw [show K.conditionPlus ∅ ω = K.realized ω from (env d L).2.1 _]
    exact series d L (K.realized ω) B (ha ω) n V hn hV

theorem psEPointDecay_of_failures (failures : PsEFailureLawStatement) (order : PsEOrderStatement)
    (expo : PsEExponentialStatement) (poly : PsEPolynomialStatement) :
    PsEPointDecayStatement := by
  intro C hC d L G B ha n k U hU hpos q hq
  have ha1 : G.toMeasure.real (pinEvent B) ≤ 1 := measureReal_le_one
  have hp := poly C _ q k hC ha hq (expo _ q k ha ha1 hq)
  have hu : 0 ≤ psEval G U := integral_nonneg hpos
  rw [failures d L G B n k U hU, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((order d L G B n 0 U hU).2 hpos)
    (pow_nonneg (sub_nonneg.mpr ha1) k)).trans (mul_le_mul_of_nonneg_right hp hu)

theorem psEDecay_of_pointDecay (aux : AuxKernelStatement) (env : PsAmbientStatement)
    (support : PsSupportStatement) (point : PsEPointDecayStatement)
    (tail : PsEIntegrateTailStatement) : PsEDecayStatement := by
  intro p C hC inv d L i B n U hn hU x s hs θ hθ k q hq
  let K := auxSpin p (swappedProfile x s θ) (amp d L i ∅)
  let V : Test d L := fun σ => |U σ|
  have hV : First n V := (support d L n U hU).1
  have hv : ∀ σ, 0 ≤ V σ := fun σ => abs_nonneg (U σ)
  have ha := ((aux p d L).2.2.2.2.2.1 (swappedProfile x s θ) (amp d L i ∅) B).2
  have hi := inv d L i B n V hn hV x s hs θ hθ hv q (zero_le_one.trans hq)
  refine tail (Env d L) (ambient d L) C q B.card n k (along p i ∅ x s V θ)
    (fun ω => psEval (K.conditionPlus ∅ ω) (fun σ => hits n k B σ * V σ))
    (negMomentTerm p i B x s θ q V) hC hq
    ((env d L).2.2 p (swappedProfile x s θ) (amp d L i ∅) ∅ _ _
      ((support d L n V hV).2 B k)) hi.1 ?_ hi.2
  intro ω
  rw [show K.conditionPlus ∅ ω = K.realized ω from (env d L).2.1 _]
  exact point C hC d L (K.realized ω) B (ha ω) n k V hV hv q hq

theorem psEUpper_of_pinned (aux : AuxKernelStatement) (env : PsAmbientStatement)
    (origin : PsOriginStatement) (pin : PsEPinnedStatement) (order : PsEOrderStatement) :
    PsEUpperStatement := by
  intro p C inv d L i B n U hn hU hu
  let s := unit d L
  let K := auxSpin p (swappedProfile 0 s 0) (amp d L i ∅)
  have ha := ((aux p d L).2.2.2.2.2.1 (swappedProfile 0 s 0) (amp d L i ∅) B).2
  have hi := inv d L i B n U hn hU 0 s (origin d L).1 0 ⟨le_rfl, zero_le_one⟩ hu n
    (Nat.cast_nonneg n)
  rw [← (origin d L).2 p i B 0 s U, ← (origin d L).2 p i ∅ 0 s U]
  refine (integral_mono ((env d L).2.2 p (swappedProfile 0 s 0) (amp d L i ∅) B n U hU)
    hi.1 ?_).trans hi.2
  intro ω
  change psEval (pinned (K.realized ω) B) U ≤
    Real.rpow ((K.realized ω).toMeasure.real (pinEvent B)) (-(n:ℝ)) * psEval (K.realized ω) U
  rw [pin d L _ B (ha ω) n U hU]
  exact mul_le_mul_of_nonneg_left ((order d L _ B n 0 U hU).2 hu)
    (Real.rpow_nonneg (ha ω).le _)

theorem psEDrop_of_order (env : PsAmbientStatement) (support : PsSupportStatement)
    (order : PsEOrderStatement) : PsEDropStatement := by
  intro p d L i B n U _ hU k
  let V : Test d L := fun σ => |U σ|
  have hV : First n V := (support d L n U hU).1
  have hi := (env d L).2.2 p (torusK d L) (amp d L i ∅) ∅
  refine integral_mono (hi _ _ ((support d L n V hV).2 B k)) (hi n V hV) ?_
  intro ω
  exact (order d L ((auxSpin p (torusK d L) (amp d L i ∅)).conditionPlus ∅ ω) B n k V hV).2
    (fun σ => abs_nonneg (U σ))

theorem psExpansionResults_of_leaves (hBasics : PsBasicsStatement) (hAux : AuxKernelStatement)
    (hRep : ReplicasStatement) (hLeaves : PsExpansionLeavesStatement) :
    PsExpansionResultsStatement := by
  obtain ⟨origin, tuple, test, support, env⟩ := hBasics
  obtain ⟨single, mass, fresh, blocks, binomial, avg, ind, expo, poly, tail⟩ := hLeaves
  have pre := psEPrefix_of_mass tuple support single mass
  have pin := psEPinned_of_prefix pre
  have failures := psEFailureLaw_of_blocks hRep test support fresh blocks
  have series := psEPointSeries_of_binomial pre failures binomial
  have order := psEOrder_of_indicator test support ind
  have point := psEPointDecay_of_failures failures order expo poly
  exact ⟨pin, fun p C hC inv =>
    ⟨psESeries_of_average hAux env support order series avg p,
      psEDecay_of_pointDecay hAux env support point tail p C hC inv,
      psEUpper_of_pinned hAux env origin pin order p C inv, psEDrop_of_order env support order p⟩⟩

end Parisi
