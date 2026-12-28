module
public import Parisi.PinnedPairing.Statements.Costs

public section
namespace Parisi
open Spatial Filter

theorem ppUniform_of_rank (rangeOK : ppRangeStatement) (rank : ppRankStatement) :
    ppUniformStatement := by
  intro A hA
  filter_upwards [rangeOK A hA, rank] with d hr hs L m b n v R spec ext
  obtain ⟨hm, hv⟩ := hr m b n v R ext
  exact ⟨hm, hv, hs L m spec hm⟩

theorem ppSigns_of_square : ppSignsStatement := by
  intro p i d L m
  have hd : 0 < (d.val:ℝ) := Nat.cast_pos.mpr d.property
  refine ⟨?_, ?_, Real.rpow_pos_of_pos hd _⟩
  · unfold g expect markedAverage
    exact MeasureTheory.integral_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  · exact add_nonneg (Real.rpow_nonneg hd.le _) (Real.sqrt_nonneg _)

theorem ppBase_of_signs (weights : ppWeightsStatement) (signs : ppSignsStatement)
    {d : Dim} {L : Side} (p : Parameters) (i : System) (m j : ℕ) (spec : SpectrumFacts d L) :
    ppFloor d m ≤ ppBase p i d L m j :=
  le_add_of_nonneg_left (mul_nonneg (weights spec j).1 (signs p i d L m).1)

theorem ppError_of_bracket (weights : ppWeightsStatement) (signs : ppSignsStatement)
    (lenBound : ppLengthStatement) (square : ppMomentSquareStatement) (bracket : ppBracketStatement) :
    ppErrorStatement := by
  intro d L p i S r A m n R j H hH spec momentsOK highOK hm rank hs radiusBound
  obtain ⟨_, hrms, hosc⟩ := highOK.1 S r n _ hs
  obtain ⟨ha, ha', hb, hb'⟩ := weights spec j
  obtain ⟨hg, hh, hf⟩ := signs p i d L m
  have hl : Real.sqrt (lengthSq S.s) ≤ Real.exp (((A:ℝ)+2)*m^3) := by
    have h : (radius S.s : ℝ) ≤ ((4*R+3:ℕ):ℝ) := Nat.cast_le.mpr hs.2.2.2.1
    exact (lenBound S.s).trans (h.trans ((le_add_of_nonneg_left zero_le_one).trans radiusBound))
  exact bracket _ _ _ _ _ _ _ _ _ _ hf.le hg hh ha ha' hb hb'
    (Real.one_le_exp (by positivity)) (Real.one_le_exp (by positivity))
    (hosc.trans (mul_le_mul_of_nonneg_left rank (by norm_num))) hrms hl
    (square d m H _ hh (momentsOK m hm i).2)

theorem ppFirstBound_of_costs (weights : ppWeightsStatement) (signs : ppSignsStatement)
    (shift : ppShiftStatement) (radiusCost : ppRadiusCostStatement)
    (slotCost : ppSlotCostStatement) (xiCost : ppXiCostStatement)
    (err : ppErrorStatement) (combine : ppCombineStatement) : ppFirstBoundStatement := by
  intro d L p i B m n v R j A C H U hC hH geo spec momentsOK highOK iter ext hm width rank pres k
  obtain ⟨N, S, r, hr, ok, hj, hs, h⟩ := pres.2 k
  have hn := ext.1.2.2.1
  have hv := ext.2.1
  have hc := radiusCost A m R hm.1 ext.2.2.2
  obtain ⟨hslots, hp⟩ := slotCost d A m B.card n v R k C ext
  have hx := xiCost A m B.card n v R k C hC hm.1 hc hslots hn hv
  have he := err p i S r A m n R j H hH spec momentsOK highOK hm rank hs hc
  have ht := iter N r m (n+k) (v+B.card) (4*R+3) (by omega) (by omega)
    hr ok (hj.trans_le pres.1) hm width i S.field
    (fun x σ τ eq => (shift S r n _ geo spec hs).1 x σ τ fun a ha => eq a (by omega))
  rw [hj] at ht
  have hX := (signs p i d L m).2.2.le.trans (ppBase_of_signs weights signs p i m j spec)
  exact combine A m C H _ _ _ _ _ hm.1 hC hX hp
    (Real.rpow_nonneg (by unfold Xi; positivity) _) hx he
    (h.trans (mul_le_mul_of_nonneg_left ht (by norm_num)))

end Parisi
