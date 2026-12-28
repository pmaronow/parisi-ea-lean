module
public import Parisi.AuxLevel.Statements.Isolation

@[expose] public section
namespace Parisi
open Spatial

theorem alDeterministic_of_scores (ha : ALCancelStatement) (ht : ALTerminalStatement)
    (hs : ALScoreDiffStatement) (hd : ALDivStatement) (hw : ALSignedScoreStatement)
    (hc : ALCollapseStatement) : ALDeterministicStatement := by
  intro p d L h
  have hA := ha p d L h
  exact hc p d L hA (hd p d L) (hw p d L hA (ht p d L h hA) (hs p d L))

theorem alIsolation_of_slots (hr : ALRegularStatement) (hi : ALIntegralsStatement)
    (hf : ALRealSlotStatement) (hs : ALSlotsStatement) (hd : ALDeterministicStatement)
    (hz : ALZeroBalanceStatement) (hl : ALLinearStatement) (ha : ALDivideStatement) :
    ALIsolationStatement := by
  intro hm ht p d L hp hu hsp k hk j hj
  have h := hi hm p d L hp hsp
  have hslots := hs p d L (hf hm ht p d L hp (hr hm p d L hp))
  have he := hz p d L hslots (hd p d L hsp) k j ⟨hk,hj⟩
  have hk' := (Finset.mem_Icc.mp hk).2
  have hj' : j ≤ depth d := by omega
  have hc := Real.sqrt_pos.mpr hu.2.1
  have hw := hl p d L _ _ _ (h.noise j hj' k) (h.cross j hj' k hk') (h.hess k hk')
    1 (Real.sqrt (delta d) / levels d) (-(if j = k then Real.sqrt (delta d) else 0))
  exact ha _ _ _ _ _ j k hc (hw.symm.trans he)

end Parisi
