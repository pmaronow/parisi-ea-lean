module
public import Parisi.GuerraFinite.Statements.Marks

public section
open MeasureTheory
namespace Parisi
open Cascade Contracts

theorem gfTail_of_valid {r : ℕ} {m : Fin (r+1) → ℝ} (hm : ValidLevels m) :
    ValidLevels (Fin.tail m) :=
  ⟨fun _ _ h => hm.1 (Fin.succ_lt_succ_iff.mpr h), fun i => hm.2 i.succ⟩

theorem gfRollLip_of_smoothing : GFRollLipStatement := by
  intro sm r
  induction r with
  | zero => exact fun _ _ _ _ _ hf => hf
  | succ r ih =>
    intro m v f hm hv hf
    have hl := ih (Fin.tail m) (Fin.tail v) f (gfTail_of_valid hm) (fun j => hv j.succ) hf
    exact (sm.2 (m 0) ⟨(hm.2 0).1.le, (hm.2 0).2.le⟩ (v 0) (hv 0) _ hl).1

theorem gfSiteRec_of_step (step : GFSiteStepStatement) (cons : GFPayConsStatement)
    (lip : GFRollLipStatement) : GFSiteRecStatement := by
  intro sm V _ r
  induction r with
  | zero =>
    intro m v f hm hv hf x
    simp [markRec, gfPay, gfWalk, gfSiteSum, gfRoll]
  | succ r ih =>
    intro m v f hm hv hf x
    have ht := gfTail_of_valid hm
    have hn : ∀ i, 0 ≤ Fin.tail v i := fun i => hv i.succ
    have hl := lip sm r _ _ f ht hn hf
    rw [markRec, gfRoll, ← step sm V (m 0) (v 0) _ x (hm.2 0) (hv 0) hl]
    refine congrArg (fun t => Real.log t / m 0) (integral_congr_ae ?_)
    apply Filter.Eventually.of_forall
    intro y
    simp_rw [cons V r v f x y]
    exact congrArg (fun t => Real.exp (m 0 * t)) (ih _ _ _ ht hn hf (gfShift (v 0) x y))

theorem gfMarkValue_of_rec (env : GFPayEnvelopeStatement) (recEq : GFSiteRecStatement) :
    GFMarkValueStatement := by
  intro gauss sm mark V _ r m v f hm hv hf x
  obtain ⟨pos, _, _, hi, eq⟩ :=
    mark r m hm _ (fun _ => iid V) (gfPay v f x) (env gauss V r v f x hf)
  exact ⟨pos, hi, eq.trans (recEq sm V r m v f hm hv hf x)⟩

end Parisi
