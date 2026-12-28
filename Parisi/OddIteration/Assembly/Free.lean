module
public import Parisi.OddIteration.Statements.Free
import Mathlib.Tactic.Positivity

public section
namespace Parisi
open Spatial

theorem oiFreePrefactor_of_cost : oiFreePrefactorStatement := by
  intro C m n v R hc
  exact mul_nonneg (mul_nonneg (sq_nonneg _)
    (pow_nonneg (mul_nonneg hc.le (Nat.cast_nonneg (n+m))) _))
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg (by positivity) (Nat.cast_nonneg R))) _)

theorem oiFreeFinish_of_cost : oiFreeFinishStatement := by
  intro weights cost d L x F N ready hd hF bound i
  have h := cost x.C x.m x.n x.v x.R ready.1 ready.2.1.1 ready.2.2.1 ready.2.2.2.1
  have hw := (weights x.p d L i x.n x.m F hd hF (len N.chain)).1
  exact (bound i).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h hw))

theorem oiFreeRules_of_parts (control : oiControlStatement) (cost : oiCostsStatement)
    (stage : oiStageStatement) (term : oiTerminalStatement) (coll : oiCollectStatement)
    (signs : oiSignsStatement) (weights : oiWeightsStatement) (stop : oiFreeStopStatement)
    (res : oiFreeResidualStatement) (pref : oiFreePrefactorStatement) :
    oiFreeRulesStatement := by
  intro d L x k F ready hd ha hc step hF
  have hm := ready.2.1.1
  have hH := (cost.1 x.C x.m x.n x.v 0 ready.1 hm).1
  have hJ := cost.2.2.1 x.C x.m x.n x.v x.R ready.1 hm
  refine ⟨hH, coll.1 _ (fun i => mul_nonneg (le_trans zero_le_one hJ.1)
    (weights x.p d L i x.n x.m F hd hF k).1), ?_⟩
  intro t h N state hN
  have ht := le_trans (Nat.le_add_right t _) state.2.2.1
  have hf : FieldFirst (x.slots t) F :=
    fun z σ τ eq => hF z σ τ (fun a ha' => eq a (lt_of_lt_of_le ha' (Nat.le_add_right _ _)))
  constructor
  · intro halt
    apply stop signs weights control.2.2.1 d L x k h F N hd hm hF hJ.1 halt
    exact fun i => (term x.p d L ha hc N x.r _ _ _ hN.1).1 i F hf
  · intro _ hj _
    obtain ⟨E, ho, err⟩ := step N x.r x.m (x.slots t) (x.sites t) (x.rad t)
      (stage.2.1 d L x t N ready ht hN hj)
    obtain ⟨charge, hnext, _⟩ := stage.2.2 d L x t N E 0 ready ht hN ho
    obtain ⟨_, hn, hv, hr, _⟩ := ready.2.2.2.2.2 t ht
    exact ⟨E.children, charge, hnext, res signs weights d L x k h F N E _ hd hF
      state.2.2.2 hH (pref x.C x.m _ _ _ ready.1) (hJ.2 _ _ _ hn hv hr)
      (fun i => err i F hf)⟩

theorem oiFreeRoot_of_rules (rules : oiFreeRulesStatement) (tree : oiTreeStatement)
    (ends : oiEndsStatement) (cost : oiCostsStatement) (weights : oiWeightsStatement)
    (finish : oiFreeFinishStatement) : oiFreeRootStatement := by
  intro d L x N F ready hd ha hc step hF hN hj i
  obtain ⟨M,hM,hEnd,hlen,heq⟩ := ends.1 d L N x.r x.n x.v x.R hN
  obtain ⟨hH,stable,rule⟩ := rules d L x (len M.chain) F ready hd ha hc step hF
  have start : oiTrack x 0 M := by
    simpa only [oiTrack, OiData.slots, OiData.sites, OiData.rad, oiRadius,
      Nat.mul_zero, Nat.add_zero] using And.intro hM hEnd
  have bound := tree d L x.m M _ _ _ _ ready.2.1.1 (hlen.trans_le hj) hH stable rule start
  rw [heq, ← hlen]
  exact finish weights cost.2.2.2.1 d L x F M ready hd hF bound i

end Parisi
