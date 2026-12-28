module
public import Parisi.Branch.Statements.Moment

namespace Parisi.Branch.Proofs

open MeasureTheory Parisi.Branch

private theorem absMean_nonneg {n : ℕ} (x : Site n) (b : Bool) (a : x.A) (g : x.G) :
    0 ≤ x.absMean b a g :=
  integral_nonneg fun _ => norm_nonneg _

private theorem norm_c_le_absMean {n : ℕ} (x : Site n) (hl : x.linked)
    (b : Bool) (a : x.A) (g : x.G) :
    ‖x.c a g b‖ ≤ x.absMean b a g := by
  have h := (hl a g b).2.1
  rw [← h]
  exact norm_integral_le_integral_norm _

public theorem BranchSizes : Parisi.BranchSizesStatement := by
  unfold Parisi.BranchSizesStatement
  intro n x hb hl hm b a g
  have hB : 0 ≤ x.d.B := hb.1
  have hmaj : 1 ≤ x.major a g := (hm.1 a g).1
  have hmm : x.m a g ≤ x.major a g := (hm.1 a g).2.1
  have hn : (2:ℝ) ≤ n := by exact_mod_cast x.d.hn
  have hnn : (0:ℝ) ≤ n := by linarith
  have hK : 0 ≤ 2 * x.d.B * n := mul_nonneg (mul_nonneg (by norm_num) hB) hnn
  have hnonneg := absMean_nonneg x b a g
  have habs := (hl a g b).2.2
  have hc := norm_c_le_absMean x hl b a g
  have key : x.absMean b a g ≤ 2 * x.d.B * n * x.major a g := by
    by_cases hbt : b = true
    · have e : (if b = true then 2 * x.d.B * n * x.m a g else x.d.B)
          = 2 * x.d.B * n * x.m a g := by simp [hbt]
      rw [e] at habs
      have h1 : 2 * x.d.B * n * x.m a g ≤ 2 * x.d.B * n * x.major a g :=
        mul_le_mul_of_nonneg_left hmm hK
      exact habs.trans h1
    · have e : (if b = true then 2 * x.d.B * n * x.m a g else x.d.B) = x.d.B := by
        simp [hbt]
      rw [e] at habs
      have h1 : 2 * x.d.B * n * 1 ≤ 2 * x.d.B * n * x.major a g :=
        mul_le_mul_of_nonneg_left hmaj hK
      have h2 : x.d.B ≤ 2 * x.d.B * n * 1 := by
        nlinarith [mul_nonneg hB (by linarith : (0:ℝ) ≤ 2 * n - 1)]
      exact habs.trans (h2.trans h1)
  refine ⟨?_, hc.trans key⟩
  rw [Real.norm_of_nonneg hnonneg]
  exact key

end Parisi.Branch.Proofs
