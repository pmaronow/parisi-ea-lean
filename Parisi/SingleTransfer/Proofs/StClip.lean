module
public import Parisi.SingleTransfer.Statements.Comparison

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory
open Parisi.ST

private lemma clamp_abs_le_nat (n : ℕ) (x : ℝ) :
    |max (-(n : ℝ)) (min (n : ℝ) x)| ≤ (n : ℝ) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clamp_abs_le_abs (n : ℕ) (x : ℝ) :
    |max (-(n : ℝ)) (min (n : ℝ) x)| ≤ |x| := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx : 0 ≤ |x| := abs_nonneg x
  refine abs_le.mpr ⟨?_, ?_⟩
  · rcases le_total (n : ℝ) |x| with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (le_min (by linarith) (neg_abs_le x))
  · exact max_le (by linarith) (le_trans (min_le_right _ _) (le_abs_self x))

private lemma mx_nonneg {d : Dim} {L : Side} (g : Obs d L) (w : W d L) : 0 ≤ mx g w := by
  obtain ⟨σ, -⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (X d L)).Nonempty)
  unfold mx Local.maxVal
  exact le_trans (abs_nonneg _) (Finset.le_sup' (fun σ => |g w σ|) (Finset.mem_univ σ))

private lemma mx_clip_le {d : Dim} {L : Side} (f : Obs d L) (n : ℕ) (w : W d L) :
    mx (stClip f n) w ≤ mx f w := by
  unfold mx Local.maxVal
  apply Finset.sup'_le
  intro σ _
  exact le_trans (clamp_abs_le_abs n (f w σ))
    (Finset.le_sup' (fun σ => |f w σ|) (Finset.mem_univ σ))

private lemma measurable_mx {d : Dim} {L : Side} (f : Obs d L)
    (hf : Measurable (Function.uncurry f)) : Measurable (mx f) := by
  have key : mx f = Finset.univ.sup' Finset.univ_nonempty
      (fun σ (w : W d L) => |f w σ|) := by
    funext w
    simp only [mx, Local.maxVal, Finset.sup'_apply]
  rw [key]
  refine Finset.measurable_sup' _ fun σ _ => ?_
  exact continuous_abs.measurable.comp (hf.comp (measurable_id.prodMk measurable_const))

private lemma measurable_clip {d : Dim} {L : Side} (f : Obs d L) (n : ℕ)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (stClip f n)) :=
  measurable_const.max (measurable_const.min hf)

private lemma uses_clip {d : Dim} {L : Side} (Z : Finset (Col d L)) (f : Obs d L) (n : ℕ)
    (hU : Uses Z f) : Uses Z (stClip f n) := by
  intro w v h
  have e : f w = f v := hU w v h
  funext σ
  show max (-(n : ℝ)) (min (n : ℝ) (f w σ)) = max (-(n : ℝ)) (min (n : ℝ) (f v σ))
  rw [congrFun e σ]

private lemma bdd_clip {d : Dim} {L : Side} (f : Obs d L) (n : ℕ) :
    Bdd (stClip f n) :=
  ⟨(n : ℝ), fun w σ => clamp_abs_le_nat n (f w σ)⟩

private lemma integrable_clip_sq {d : Dim} {L : Side} (f : Obs d L) (n : ℕ)
    (hf : Measurable (Function.uncurry f))
    (hi : Integrable (fun w => mx f w ^ 2) (μ d L)) :
    Integrable (fun w => mx (stClip f n) w ^ 2) (μ d L) := by
  refine Integrable.mono' hi
    ((measurable_mx _ (measurable_clip f n hf)).pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun w => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (mx_nonneg _ w) (mx_clip_le f n w) 2

private lemma rmsF_clip_le {d : Dim} {L : Side} (f : Obs d L) (n : ℕ)
    (hf : Measurable (Function.uncurry f))
    (hi : Integrable (fun w => mx f w ^ 2) (μ d L)) :
    rmsF (stClip f n) ≤ rmsF f := by
  unfold rmsF
  apply Real.sqrt_le_sqrt
  exact integral_mono (integrable_clip_sq f n hf hi) hi
    (fun w => pow_le_pow_left₀ (mx_nonneg _ w) (mx_clip_le f n w) 2)

public theorem StClip : Parisi.StClipStatement := by
  unfold Parisi.StClipStatement
  intro d L Z f hU hm hi n
  exact ⟨uses_clip Z f n hU, measurable_clip f n hm, bdd_clip f n,
    rmsF_clip_le f n hm hi⟩

end Parisi.SingleTransfer.Proofs
