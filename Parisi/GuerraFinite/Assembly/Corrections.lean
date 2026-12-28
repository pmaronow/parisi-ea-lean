module
public import Parisi.GuerraFinite.Statements.Corrections
import Mathlib.Tactic.Ring

public section
open MeasureTheory Set
namespace Parisi
open Cascade Contracts

theorem gfAffineRoll_of_step (step : GFAffineStepStatement) : GFAffineRollStatement := by
  intro r
  induction r with
  | zero => intro m v hv; funext x; simp [gfRoll]
  | succ r ih =>
    intro m v hv
    funext x
    rw [gfRoll, ih (Fin.tail m) (Fin.tail v) (fun i => hv i.succ), step _ _ _ _ (hv 0), Fin.sum_univ_succ]
    simp only [Fin.tail_def]
    ring

theorem gfLinearValue_of_cdf (step : GFAffineStepStatement) (roll : GFAffineRollStatement)
    (cdf : GFCdfIntegralStatement) (value : GFIndicatorValueStatement)
    (tel : GFTelescopeStatement) (momentEq : GFMomentIntegralStatement)
    (gaps : GFGapsStatement) : GFLinearValueStatement := by
  intro r p ν q h
  have hy := (gaps r p q h.1).1
  have he : (∫ x, gfIndicator q (gfY p q) x ∂ν.toMeasure) =
      gfY p q (Fin.last r) - p.t * moment ν 2 / 2 := by
    rw [← momentEq]
    apply integral_congr_ae
    filter_upwards [h.2.2] with x hx
    obtain ⟨k, rfl⟩ := hx
    exact value tel r q _ h.1 k
  rw [gfScalar, roll _ _ _ hy.2, step _ _ _ _ hy.1, ← Finset.sum_div,
    (cdf ν r q (gfY p q)).2, he]
  unfold gfPenalty gfTop gfY
  ring

theorem gfGridValue_of_fold (lip : GFRollLipStatement) (term : GFTerminalLipStatement)
    (gaps : GFGapsStatement) (mass : GFTopMassStatement) (grid : GFListGridStatement)
    (fold : GFGridFoldStatement) (shift : GFRollShiftStatement) : GFGridValueStatement := by
  intro fr sm r p ν q h hm x
  have hz := (gaps r p q h.1).2
  have hl := lip sm r _ _ _ hm hz.2 term
  have ht : 0 ≤ p.t * (1 - gfTop q) :=
    mul_nonneg p.ht.le (sub_nonneg.mpr (q (Fin.last r)).property.2)
  have he : smooth 1 (p.t * (1 - gfTop q)) terminal = fun y => terminal y + gfExtra p q :=
    funext (sm.1 _ ht)
  have hroot := (sm.2 0 ⟨le_rfl, zero_le_one⟩ _ hz.1 _ hl).2.2.1
  rw [grid fr p ν r q h, fold p ν r q, mass ν r q h, he]
  unfold gfScalar
  rw [shift sm lip r _ _ _ _ hm hz.2 term, hroot, add_sub_cancel_right]

end Parisi
