module
public import Parisi.SwapRemainder.Statements.Mask

namespace Parisi.SwapRemainder.Proofs

public theorem SRMaskError : Parisi.SRMaskErrorStatement := by
  unfold Parisi.SRMaskErrorStatement
  intro d L M F B b s sw σ a v ha hM hF hB hbad hvar
  unfold Parisi.sRMaskVariation at hvar
  obtain ⟨g, hg0, hgsum, hgb⟩ := hvar
  have hflag : ∀ z, 0 ≤ Parisi.sRMaskFlag B b s z := by
    intro z
    unfold Parisi.sRMaskFlag
    split_ifs <;> norm_num
  refine ⟨fun z => a * (Parisi.sRMaskFlag B b s z + g z), ?_, ?_⟩
  · calc ∑ z, a * (Parisi.sRMaskFlag B b s z + g z)
        = a * ((∑ z, Parisi.sRMaskFlag B b s z) + ∑ z, g z) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ a * (2 * (B.card:ℝ) + 4 * (v:ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) ha
  · intro x y
    show |Parisi.sRMaskMatrix M F B b s sw σ x y - F.value σ x * M x y|
      ≤ a * (Parisi.sRMaskFlag B b s (y-x) + g (y-x))
    by_cases hb : Parisi.sRMaskBad B b s x y
    · have hm : Parisi.sRMaskMatrix M F B b s sw σ x y = 0 := by
        unfold Parisi.sRMaskMatrix
        simp [hb]
      have hf : Parisi.sRMaskFlag B b s (y-x) = 1 := hbad x y hb
      rw [hm, hf, zero_sub, abs_neg, abs_mul]
      have h1 : |F.value σ x| * |M x y| ≤ 1 * a :=
        mul_le_mul (hF x) (hM x y) (abs_nonneg _) zero_le_one
      have h2 : 0 ≤ a * g (y-x) := mul_nonneg ha (hg0 _)
      nlinarith
    · have hm : Parisi.sRMaskMatrix M F B b s sw σ x y
          = F.value (Parisi.sRMaskMove sw b s y σ) x * M x y := by
        unfold Parisi.sRMaskMatrix
        simp [hb]
      rw [hm, ← sub_mul, abs_mul]
      have h1 : |F.value (Parisi.sRMaskMove sw b s y σ) x - F.value σ x| * |M x y|
          ≤ g (y-x) * a :=
        mul_le_mul (hgb x y) (hM x y) (abs_nonneg _) (hg0 _)
      have h2 : 0 ≤ a * Parisi.sRMaskFlag B b s (y-x) := mul_nonneg ha (hflag _)
      nlinarith

end Parisi.SwapRemainder.Proofs
