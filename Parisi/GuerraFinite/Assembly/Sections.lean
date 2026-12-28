module
public import Parisi.GuerraFinite.Statements.Sections

public section
open MeasureTheory
namespace Parisi
open Cascade

theorem gfLeafLift_of_spin (spin : GFSpinRefStatement) (leaf : GFLeafIntStatement) :
    GFLeafLiftStatement := by
  intro V _ _ r h w H F c hi hp hs
  have hz : 0 < partition (gfField h) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [(leaf spin V r h w H F c hi hs).2, Real.log_div (mul_pos (Real.exp_pos _) hp).ne' hz.ne',
    Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, gfBase]

theorem gfAtSection_of_marks (liftEq : GFLeafLiftStatement) (markEq : GFMarkValueStatement) :
    GFAtSectionStatement := by
  intro gauss sm mark V Ω _ _ r h H m v f hm hv hf a x c fac
  obtain ⟨pos, hi, he⟩ := markEq gauss sm mark V r m v f hm hv hf x
  let P := markedLaw m (fun _ => iid V)
  have : IsProbabilityMeasure P := by unfold P markedLaw; infer_instance
  have eq : gfSection h m H a = ∫ wz, c + gfMarkLog (gfPay v f x) wz - gfBase h ∂P := by
    apply integral_congr_ae
    filter_upwards [pos] with wz hw
    exact liftEq V r h wz.1 (H (a, wz.2)) (fun α => gfPay v f x (pathMarks α wz.2))
      c hw.1 hw.2 (fac wz.2)
  change Integrable _ P at hi
  change (∫ wz, gfMarkLog (gfPay v f x) wz ∂P) = _ at he
  have ha : Integrable (fun wz => c + gfMarkLog (gfPay v f x) wz) P := (integrable_const c).add hi
  rw [eq, integral_sub ha (integrable_const (gfBase h))]
  rw [integral_add (integrable_const c) hi, he, integral_const, integral_const,
    probReal_univ, one_smul, one_smul]

theorem gfSectionA_of_spin (atSec : GFAtSectionStatement) (gaps : GFGapsStatement)
    (spin : GFSpinAStatement) : GFSectionAStatement := by
  intro gauss sm mark V _ _ r p q h m hq hm a
  exact atSec gauss sm mark V _ r h (gfHA p q) m (gfGap (gfY p q)) id hm
    (gaps r p q hq).1.2 LipschitzWith.id a _ _ (spin V r p q h a)

theorem gfSectionB_of_spin (atSec : GFAtSectionStatement) (gaps : GFGapsStatement)
    (term : GFTerminalLipStatement) (prod : GFSpinProductStatement) (spin : GFSpinBStatement) :
    GFSectionBStatement := by
  intro gauss sm mark V _ _ r p q h m hq hm a
  simpa only [zero_add] using atSec gauss sm mark V _ r h (gfHB p q) m (gfGap (gfZ p q))
    terminal hm (gaps r p q hq).2.2 term a (gfShift (gfZ p q 0) h a) 0 (spin prod V r p q h a)

end Parisi
