module
public import Parisi.WeightedInterpolation.Statements.Product
public import Parisi.WeightedInterpolation.Assembly.Finite

namespace Parisi.WeightedInterpolation.Proofs

open Parisi.WeightedInterpolation

private theorem sb_abs_le_l1 {S : Type} [Fintype S] (v : S → ℝ) (i : S) :
    |v i| ≤ ∑ j, |v j| :=
  Finset.single_le_sum (f := fun j => |v j|) (fun j _ => abs_nonneg (v j))
    (Finset.mem_univ i)

private theorem sb_l1_nonneg {S : Type} [Fintype S] (v : S → ℝ) :
    0 ≤ ∑ j, |v j| :=
  Finset.sum_nonneg fun j _ => abs_nonneg (v j)

private theorem sb_mix_abs_le {I : Type} [Fintype I] {m : ℕ} (U V : Factor I m)
    {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (z : Inputs m) (i : I) :
    |mix U V s t z i| ≤ |field U z.1 i| + |field V z.2 i| := by
  unfold mix
  calc |s * field U z.1 i + t * field V z.2 i|
      ≤ |s * field U z.1 i| + |t * field V z.2 i| := abs_add_le _ _
    _ = |s| * |field U z.1 i| + |t| * |field V z.2 i| := by rw [abs_mul, abs_mul]
    _ ≤ |field U z.1 i| + |field V z.2 i| :=
        add_le_add (mul_le_of_le_one_left (abs_nonneg _) hs)
          (mul_le_of_le_one_left (abs_nonneg _) ht)

private theorem sb_pair_le_budget {I : Type} [Fintype I] {m : ℕ} (U V : Factor I m)
    (z : Inputs m) (i : I) :
    |field U z.1 i| + |field V z.2 i| ≤ budget U V z := by
  unfold budget
  linarith [sb_abs_le_l1 (field U z.1) i, sb_abs_le_l1 (field V z.2) i]

private theorem sb_left_bound {I : Type} [Fintype I] (w : I → ℝ) (hw : Weights w)
    {m : ℕ} (U V : Factor I m) (s t : ℝ) (z : Inputs m) :
    |leftAvg w U V s t z| ≤ budget U V z := by
  have hf := gibbsFacts I w hw (mix U V s t z)
  unfold leftAvg
  apply hf.2.2.2.1 (field U z.1) (budget U V z)
  intro i
  unfold budget
  linarith [sb_abs_le_l1 (field U z.1) i, sb_l1_nonneg (field V z.2)]

private theorem sb_right_bound {I : Type} [Fintype I] (w : I → ℝ) (hw : Weights w)
    {m : ℕ} (U V : Factor I m) (s t : ℝ) (z : Inputs m) :
    |rightAvg w U V s t z| ≤ budget U V z := by
  have hf := gibbsFacts I w hw (mix U V s t z)
  unfold rightAvg
  apply hf.2.2.2.1 (field V z.2) (budget U V z)
  intro i
  unfold budget
  linarith [sb_abs_le_l1 (field V z.2) i, sb_l1_nonneg (field U z.1)]

private theorem sb_sample_bound {I : Type} [Fintype I] (w : I → ℝ) (hw : Weights w)
    {m : ℕ} (U V : Factor I m) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (z : Inputs m) :
    |sample w U V s t z| ≤ |logZ w 0| + budget U V z := by
  have hf := gibbsFacts I w hw (mix U V s t z)
  have hK : ∀ i, |mix U V s t z i - (0 : I → ℝ) i| ≤ budget U V z := by
    intro i
    rw [Pi.zero_apply, sub_zero]
    exact le_trans (sb_mix_abs_le U V hs ht z i) (sb_pair_le_budget U V z i)
  have hL := hf.2.2.2.2 0 (budget U V z) hK
  unfold sample
  linarith [abs_sub_abs_le_abs_sub (logZ w (mix U V s t z)) (logZ w 0)]

public theorem SampleBound : Parisi.WeightedInterpolation.SampleBoundStatement := by
  intro I _ w hw m U V s t z
  refine ⟨sb_left_bound w hw U V s t z, sb_right_bound w hw U V s t z, ?_⟩
  intro hs ht
  exact sb_sample_bound w hw U V hs ht z

end Parisi.WeightedInterpolation.Proofs
