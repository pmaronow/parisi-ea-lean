module
public import Parisi.OddIteration.Statements.Pinned

public section
namespace Parisi
open Spatial

theorem oiKeepWitness_of_bounds (cost : oiLocalCostStatement)
    (form : oiWeakenFormStatement) (signal : oiWeakenSignalStatement)
    (good : oiKeepGoodStatement) : oiKeepWitnessStatement := by
  intro d L x t b N E F ready ht hw terms small
  have space := ready.2.2.2.2.2
  obtain ⟨_, hn, hv, _, _⟩ := space t ht.le
  have h := (cost x.C x.m x.n x.v b ready.1 ready.2.1.1).2 _ _ hn hv
  exact ⟨good form signal d L x t N E F (space (t+1) ht) hw terms,
    small.1.trans h.2.1, small.2.trans h.2.2⟩

theorem oiKeepEval_of_add : oiKeepEvalStatement := by
  intro p d L i B F E
  unfold Expansion.pinnedAt
  rw [add_assoc]
  simp only [oiKeep, show ∀ f : Node d L → ℝ, evalList [] f = 0 from fun _ => rfl, zero_add]

theorem oiPinRules_of_parts (control : oiControlStatement) (cost : oiCostsStatement)
    (stage : oiStageStatement) (term : oiTerminalStatement) (coll : oiCollectStatement)
    (signs : oiSignsStatement) (keep : oiKeepWitnessStatement) (shrink : oiContractStatement)
    (stop : oiPinStopStatement) (res : oiPinResidualStatement) :
    oiPinRulesStatement := by
  intro d L x k A K D P B F setup ha hc comp step
  obtain ⟨ready, reg, near, _, _, _, hd⟩ := id setup
  have hH := (cost.1 x.C x.m x.n x.v B.card ready.1 ready.2.1.1).1
  have sign := signs x.p d L hd
  have stable : oiStable (oiCert x D P B F) :=
    coll.2.2 x.p d L ha B F x.r x.m x.capN x.capV x.capR (oiPLoss x D P) (fun i =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) sign.1)
        (sign.2.2 i x.m).2)
  refine ⟨hH, stable, ?_⟩
  intro t h N state hN
  have ht := le_trans (Nat.le_add_right t _) state.2.2.1
  have hreg := reg t ht
  constructor
  · intro halt
    apply stop coll.2.1 signs control.2.2.1 cost.2.2.2.2.2 d L x A h D P B F N setup halt
    intro i
    exact (term x.p d L ha hc N x.r _ _ _ hN.1.1).2 i B F K P (A+100) x.m
      hN.2.1 (comp i _ hreg.1)
  · intro _ hj live
    have pin : pinInput B N F x.r (A+100) x.m (x.slots t) (x.sites t) (x.rad t) :=
      ⟨near, hreg, ready.2.2.2.2.1.trans (ready.2.2.2.2.2 t ht).1, hN.2.1, hN.1.1,
       hN.2.2.1, hN.2.2.2.1, hj.le⟩
    have ok := stage.2.1 d L x t N ready ht hN.1 hj
    obtain ⟨E, ho, ch, sg, sm, cv, cw, cm, err⟩ :=
      step B N F x.r x.m _ _ _ pin ok hN.2.2.2.2
    obtain ⟨charge, _, hnext⟩ := stage.2.2 d L x t N E B.card ready ht hN.1 ho
    have out := keep d L x t B.card N E F ready live hN.2.2.1 ⟨sg,cv,cw⟩ ⟨sm,cm⟩
    exact ⟨E.children, charge, hnext F hN ch,
      res oiKeepEval_of_add signs cost.2.2.2.2.2 shrink d L x A h D P B F N E
        setup hH stable out err⟩

theorem oiPinRoot_of_rules (rules : oiPinRulesStatement) (tree : oiTreeStatement)
    (cost : oiCostsStatement) (signs : oiSignsStatement)
    (finish : oiPinFinishStatement) : oiPinRootStatement := by
  intro d L x A K D P B F N setup ha hc comp step input hs he
  obtain ⟨hH,stable,rule⟩ := rules d L x (len N.chain) A K D P B F setup ha hc comp step
  obtain ⟨_,reg,_,hf,hn,hw,hj,hj'⟩ := input
  have start : oiPTrack x F 0 N := by
    simp only [oiPTrack, oiTrack, OiData.slots, OiData.sites, OiData.rad, oiRadius,
      Nat.mul_zero, Nat.add_zero]
    exact ⟨⟨hn,he⟩,hf,hw,hj,hs⟩
  have bound := tree d L x.m N _ _ _ _ reg.1.2.1 hj' hH stable rule start
  exact finish cost.2.2.2.2.1 cost.2.2.2.2.2 signs d L x A D P B F _
    setup reg bound

end Parisi
