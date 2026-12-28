module
public import Parisi.OddIteration.Statements.Collect

namespace Parisi.OddIteration.Proofs

public theorem OiStableLift : Parisi.oiStableLiftStatement := by
  intro hFree hEmpty hMerge p d L haux B F r m n v R loss hloss
  have hcomb := hFree loss hloss
  unfold Parisi.oiStable at hcomb ⊢
  refine ⟨?_, ?_, ?_⟩
  ·
    simp only [Parisi.oiPin]
    refine ⟨Parisi.oiEmpty d L, (hEmpty d L F r m n v R).1, ?_⟩
    intro i
    simp [(hEmpty d L F r m n v R).2 p i B]
  ·
    intro a b z ha hab hz
    simp only [Parisi.oiPin] at hz ⊢
    obtain ⟨E, hE, hfree⟩ := hz
    refine ⟨E, ⟨hE.1, le_trans hE.2.1 hab, le_trans hE.2.2 hab⟩, ?_⟩
    intro i
    exact le_trans (hfree i) (mul_le_mul_of_nonneg_right hab (hloss i))
  ·
    intro a b s z y ha hb hz hy
    simp only [Parisi.oiPin] at hz hy ⊢
    obtain ⟨E, hE, hzE⟩ := hz
    obtain ⟨G, hG, hyG⟩ := hy
    have hm := hMerge p d L haux B F r m n v R s a b E G hE hG
    have h2 := hcomb.2.2 a b s _ _ ha hb hzE hyG
    refine ⟨Parisi.oiCombine s E G, hm.1, ?_⟩
    intro i
    have h3 := h2 i
    dsimp only at h3 ⊢
    rw [hm.2 i]
    convert h3 using 2
    ring

end Parisi.OddIteration.Proofs
