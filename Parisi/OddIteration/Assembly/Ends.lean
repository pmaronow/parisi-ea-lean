module
public import Parisi.OddIteration.Statements.Ends

public section
namespace Parisi
open Spatial

theorem oiEnds_of_leaves (hp : oiEProductStatement) (hd : oiEDiagonalStatement)
    (hr : oiERightStatement) (hl : oiELeftStatement) (hok : oiERestoreOKStatement)
    (he : oiERestoreEvalStatement) : oiEndsStatement := by
  constructor
  · intro d L N r n v R hN
    obtain ⟨M, hM, hEnd, hj, _, hval⟩ := hr hp hd d L N r n v R hN
    refine ⟨M, hM, hEnd, hj, ?_⟩
    intro p i F
    unfold Node.eval pairing
    rw [hval]
  · intro p c D A d L _hc htrim B N F r m n v R h
    obtain ⟨hb, ha, hR, hf, hn, hw, hj, hj'⟩ := h
    obtain ⟨M, hM, hEnd, hlen, hwidth, hval⟩ := hr hp hd d L N r n v R hn
    have hm : pinInput B M F r A m n v R :=
      ⟨hb, ha, hR, hf, hM, by rw [hwidth]; exact hw,
        by rw [hlen]; exact hj, by rw [hlen]; exact hj'⟩
    obtain ⟨K, G, P, hk, hs, ht, hz, hP, hG, hchain, hinput, hcarry⟩ :=
      hl hp hd d L B M F r A m n v R hm hEnd
    obtain ⟨E, hnil, hsig, hmass, hvalid, hcw, hcm, herr⟩ :=
      htrim B K G r m n v R hk hs ht
    have hgrow : R ≤ growRadius c m R := by
      unfold growRadius
      refine (Nat.le_add_left R 2).trans (Nat.le_mul_of_pos_left _ ?_)
      exact Nat.ceil_pos.mpr (Real.exp_pos _)
    obtain ⟨hmass', heval⟩ := he d L F G P E hnil hcarry
    refine ⟨oiERestore P E, rfl, ?_, hmass'.trans_le hmass, hvalid, hcw, hcm, ?_⟩
    · exact hok d L F G P E r m n R (enlarge c m n) (enlarge c m v) (growRadius c m R)
        (Nat.le_add_right n _) hgrow hz hP hG hsig
    · intro i
      have hroot : N.pin p i B F = K.pin p i B G := by
        unfold Node.pin pinnedPair
        rw [hval, hchain, hinput]
        exact congrArg (expect p i B) (funext fun σ => hcarry K.chain K.input.value σ 0)
      rw [hroot, heval p i B]
      exact herr i

end Parisi
