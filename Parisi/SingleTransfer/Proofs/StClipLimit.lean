module
public import Parisi.SingleTransfer.Statements.Comparison

namespace Parisi.SingleTransfer.Proofs

open Parisi Spatial Local Parisi.ST Contracts
open MeasureTheory Filter Topology

private lemma abs_clip_le (x : ℝ) (n : ℕ) :
    |max (-(n : ℝ)) (min (n : ℝ) x)| ≤ |x| := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx1 := le_abs_self x
  have hx2 := neg_abs_le x
  have hx3 := abs_nonneg x
  rw [abs_le]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

private lemma abs_weighted_sum_le {ι : Type} [Fintype ι] (c g : ι → ℝ) (M : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1) (hg : ∀ i, |g i| ≤ M) :
    |∑ i, c i * g i| ≤ M := by
  calc |∑ i, c i * g i| ≤ ∑ i, |c i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, c i * |g i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hc i)]
    _ ≤ ∑ i, c i * M := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (hc i)
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

private lemma abs_le_mx {d : Dim} {L : Side} (f : Obs d L) (w : W d L) (σ : X d L) :
    |f w σ| ≤ Parisi.ST.mx f w := by
  unfold Parisi.ST.mx Parisi.Local.maxVal
  exact Finset.le_sup' (fun τ => |f w τ|) (Finset.mem_univ σ)

private lemma abs_stClip_le {d : Dim} {L : Side} (f : Obs d L) (n : ℕ) (w : W d L) (σ : X d L) :
    |stClip f n w σ| ≤ |f w σ| :=
  abs_clip_le (f w σ) n

private lemma abs_weighted_le {p : Parameters} {s : ℝ} {d : Dim} {L : Side} (e : Env d L)
    (hpos : (∀ σ, 0 < wt p s e σ) ∧ ∑ σ, wt p s e σ = 1) (g : X d L → ℝ) (M : ℝ)
    (hg : ∀ σ, |g σ| ≤ M) :
    |∑ σ, wt p s e σ * g σ| ≤ M :=
  abs_weighted_sum_le (wt p s e) g M (fun σ => (hpos.1 σ).le) hpos.2 hg

private lemma measurable_slice {d : Dim} {L : Side} (g : Obs d L)
    (hg : Measurable (Function.uncurry g)) (σ : X d L) :
    Measurable (fun e : Env d L => g e.1 σ) :=
  hg.comp (measurable_fst.prodMk measurable_const)

private lemma measurable_weighted {p : Parameters} {s : ℝ} {d : Dim} {L : Side}
    (hw : ∀ σ, Measurable (fun e : Env d L => wt p s e σ)) (g : Obs d L)
    (hg : ∀ σ, Measurable (fun e : Env d L => g e.1 σ)) :
    Measurable (fun e : Env d L => ∑ σ, wt p s e σ * g e.1 σ) :=
  Finset.measurable_sum Finset.univ fun σ _ => (hw σ).mul (hg σ)

private lemma measurable_clip_slice {d : Dim} {L : Side} (g : Obs d L)
    (hg : ∀ σ, Measurable (fun e : Env d L => g e.1 σ)) (n : ℕ) (σ : X d L) :
    Measurable (fun e : Env d L => stClip g n e.1 σ) :=
  measurable_const.max (measurable_const.min (hg σ))

private lemma eventually_clip_eq (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, max (-(n : ℝ)) (min (n : ℝ) x) = x := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : |x| ≤ (n : ℝ) := le_trans hN (by exact_mod_cast hn)
  obtain ⟨h2, h3⟩ := abs_le.mp h1
  rw [min_eq_right h3, max_eq_right h2]

private lemma tendsto_weighted_clip {p : Parameters} {s : ℝ} {d : Dim} {L : Side}
    (f : Obs d L) (e : Env d L) :
    Tendsto (fun n : ℕ => ∑ σ, wt p s e σ * stClip f n e.1 σ) atTop
      (𝓝 (∑ σ, wt p s e σ * f e.1 σ)) := by
  refine tendsto_finsetSum Finset.univ fun σ _ => ?_
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_clip_eq (f e.1 σ)] with n hn
  simp only [stClip, hn]

public theorem StClipLimit : Parisi.StClipLimitStatement := by
  intro p d L s f hw hpos hmeas hint
  have hslice : ∀ σ, Measurable (fun e : Env d L => f e.1 σ) :=
    fun σ => measurable_slice f hmeas σ
  have hsum : Measurable (fun e : Env d L => ∑ σ, wt p s e σ * f e.1 σ) :=
    measurable_weighted hw f hslice
  have hclipSum : ∀ n : ℕ,
      Measurable (fun e : Env d L => ∑ σ, wt p s e σ * stClip f n e.1 σ) :=
    fun n => measurable_weighted hw (stClip f n)
      (fun σ => measurable_clip_slice f hslice n σ)
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' hint hsum.aestronglyMeasurable (ae_of_all _ fun e => ?_)
    simp only [Real.norm_eq_abs]
    exact abs_weighted_le e (hpos e) (fun σ => f e.1 σ) (Parisi.ST.mx f e.1)
      (fun σ => abs_le_mx f e.1 σ)
  · unfold Parisi.ST.avg
    refine tendsto_integral_of_dominated_convergence (fun e => Parisi.ST.mx f e.1)
      (fun n => (hclipSum n).aestronglyMeasurable) hint
      (fun n => ae_of_all _ fun e => ?_) (ae_of_all _ fun e => tendsto_weighted_clip f e)
    simp only [Real.norm_eq_abs]
    exact abs_weighted_le e (hpos e) (fun σ => stClip f n e.1 σ) (Parisi.ST.mx f e.1)
      (fun σ => le_trans (abs_stClip_le f n e.1 σ) (abs_le_mx f e.1 σ))

end Parisi.SingleTransfer.Proofs
