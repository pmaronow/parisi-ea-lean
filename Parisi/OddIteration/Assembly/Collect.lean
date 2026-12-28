module
public import Parisi.OddIteration.Statements.Collect

public section
namespace Parisi

theorem oiMerge_of_parts (hf : oiFormFirstStatement) (hl : oiExpectLinStatement)
    (hg : oiCombineGoodStatement) (hm : oiCombineMassStatement)
    (hv : oiCombineValueStatement) (he : oiCombineEvalStatement) : oiMergeStatement := by
  intro p d L ha B F r m n v R s a b E G hE hG
  obtain ⟨hs, hu⟩ := hm d L s E G
  refine ⟨⟨hg d L F r m n v R s E G hE.1 hG.1, ?_, ?_⟩, ?_⟩
  · rw [hs]
    exact add_le_add (mul_le_mul_of_nonneg_left hE.2.1 (abs_nonneg s)) hG.2.1
  · rw [hu]
    exact add_le_add (mul_le_mul_of_nonneg_left hE.2.2 (abs_nonneg s)) hG.2.2
  · intro i
    exact he hf hl hv p d L ha i B F n R s E G hE.1.1 hG.1.1 hE.1.2.2.1 hG.1.2.2.1

theorem oiCollect_of_merge (hf : oiFreeStableStatement) (he : oiEmptyStatement)
    (hm : oiMergeStatement) (hl : oiStableLiftStatement) : oiCollectStatement :=
  ⟨hf, he, hl hf he hm⟩

end Parisi
