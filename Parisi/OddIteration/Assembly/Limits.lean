module
public import Parisi.OddIteration.Statements.Limits
import Mathlib.Tactic.Positivity

public section
namespace Parisi
open Spatial Contracts Filter

theorem oiFreeLimit_of_root (supply : oiSupplyStatement) (scalars : oiScalarsStatement)
    (root : oiFreeRootStatement) : oiFreeLimitStatement := by
  intro chain aux p C hC step
  refine (supply.1.and (scalars.and (chain.2.1.and step))).mono ?_
  intro d hd L N r m n v R hn hv hr hN hj hm hs i F hF
  let x : OiData d L := ⟨p,C,r,m,n,v,R⟩
  exact root d L x N F (hd.1 L x hC hm hn hv hr hs) hd.2.1 (aux p d L)
    (hd.2.2.1 L) (hd.2.2.2 L) hF hN hj i

theorem oiPinLimit_of_root (supply : oiSupplyStatement) (scalars : oiScalarsStatement)
    (ends : oiEndsStatement) (root : oiPinRootStatement) : oiPinLimitStatement := by
  intro chain aux series p C A hC hA step
  obtain ⟨D, hD, hs⟩ := step
  obtain ⟨K, _, _, hp⟩ := series p
  obtain ⟨P, hP, sums⟩ := hp (A+100) (hA.trans (Nat.le_add_right _ _))
  have hout : 0 < oiOut C D P A := by
    unfold oiOut oiPinExp
    positivity
  refine ⟨oiOut C D P A, hout, ?_⟩
  refine ((supply.2 A hA).and (scalars.and (chain.2.1.and hs))).mono ?_
  intro d hd L
  apply ends.2 p 60 _ A d L (Nat.succ_le_succ (Nat.zero_le 59))
  intro B N F r m n v R input start last
  let x : OiData d L := ⟨p,C,r,m,n,v,R⟩
  obtain ⟨ready, reg⟩ := hd.1 L x B.card hC input.2.1 input.2.2.1
  have setup : oiPinSetup x B A D P := ⟨ready, reg, input.1, hA, hD, hP, hd.2.1⟩
  obtain ⟨E, ⟨⟨nil, sig, valid, width⟩, mass, corr⟩, err⟩ :=
    root d L x A K D P B F N setup (aux p d L) (hd.2.2.1 L)
      (fun i a => sums d L i B m a) (hd.2.2.2 L) input start last
  exact ⟨E,nil,sig,mass,valid,width,corr,err⟩

end Parisi
