module
public import Parisi.NearFull.Statements.Rows

@[expose] public section
namespace Parisi
open Local

theorem nfControl_of_rows (valid : nfValidStatement) (rows : nfRowsStatement)
    (bound : nfRowLeStatement) : nfControlStatement := by
  intro V _ _ K C α s hK hC hα
  have hv := valid V K α s hK (lt_trans one_half_pos hα.1)
  have hr := bound V K C α s hK hC hα
  refine ⟨hv.1, hv.2, hr, ?_⟩
  intro i
  by_cases hi : i ∈ s
  · exact ((rows V K α s).1 ⟨i, hi⟩).1.le.trans (hr ⟨i, hi⟩)
  · rw [((rows V K α s).2 i hi).1]
    exact zero_le_one.trans (nfRadius C).property

theorem nfStats_of_rows (rows : nfRowsStatement) (av : nfMeanStatement) : nfStatsStatement := by
  intro V _ _ _ K α s hs
  obtain ⟨inside, outside⟩ := rows V K α s
  have h := av V s hs
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_zero, add_zero] using
      h (row (retained K α s)) (row (restored K α s)) 0
        (fun i => (inside i).1) (fun i hi => (outside i hi).1)
  · simpa only [thin, mul_zero, add_zero] using
      h (rowSq (retained K α s)) (rowSq (restored K α s)) 0
        (fun i => (inside i).2) (fun i hi => (outside i hi).2)
  · unfold defect
    rw [← mul_one (1 - nfFraction s)]
    apply h
    · intro i
      rw [(inside i).1]
    · intro i hi
      simp [(outside i hi).1]

end Parisi
