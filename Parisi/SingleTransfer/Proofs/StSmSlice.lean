module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private instance stSm_isProb (d : Parisi.Dim) (L : Parisi.Side) :
    IsProbabilityMeasure (Parisi.ST.μ d L) := by
  unfold Parisi.ST.μ
  infer_instance

private lemma rot_measurable (d : Parisi.Dim) (L : Parisi.Side)
    (Z : Finset (Parisi.ST.Col d L)) (θ : ℝ) (w : Parisi.ST.W d L) :
    Measurable (fun y : Parisi.ST.W d L => Parisi.ST.rot Z θ w y) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ Z
  · simp only [Parisi.ST.rot, hi, ↓reduceIte]
    exact measurable_const.add ((measurable_pi_apply i).const_mul _)
  · simp only [Parisi.ST.rot, hi, ↓reduceIte]
    exact measurable_const

private lemma slice_measurable (d : Parisi.Dim) (L : Parisi.Side)
    (Z : Finset (Parisi.ST.Col d L)) (θ : ℝ) (f : Parisi.ST.Obs d L)
    (hf : Measurable (Function.uncurry f)) (w : Parisi.ST.W d L) (σ : Parisi.ST.X d L) :
    Measurable (Parisi.ST.Sm.slice Z θ f w σ) :=
  hf.comp ((rot_measurable d L Z θ w).prodMk measurable_const)

private lemma stSmooth_bound (d : Parisi.Dim) (L : Parisi.Side)
    (Z : Finset (Parisi.ST.Col d L)) (θ : ℝ) (f : Parisi.ST.Obs d L) (B : ℝ)
    (hB : ∀ w σ, |f w σ| ≤ B) (w : Parisi.ST.W d L) (σ : Parisi.ST.X d L) :
    |Parisi.ST.stSmooth Z θ f w σ| ≤ |B| := by
  have hC : ∀ y : Parisi.ST.W d L, ‖f (Parisi.ST.rot Z θ w y) σ‖ ≤ |B| := fun y => by
    rw [Real.norm_eq_abs]
    exact (hB _ _).trans (le_abs_self B)
  have key := norm_integral_le_of_norm_le_const
    (μ := Parisi.ST.μ d L) (f := fun y => f (Parisi.ST.rot Z θ w y) σ)
    (Filter.Eventually.of_forall hC)
  unfold Parisi.ST.stSmooth
  rw [← Real.norm_eq_abs]
  refine key.trans (le_of_eq ?_)
  simp

private lemma slice_growth (d : Parisi.Dim) (L : Parisi.Side)
    (Z : Finset (Parisi.ST.Col d L)) (θ : ℝ) (f : Parisi.ST.Obs d L) (B : ℝ)
    (hB : ∀ w σ, |f w σ| ≤ B) (hf : Measurable (Function.uncurry f))
    (w : Parisi.ST.W d L) (σ : Parisi.ST.X d L) :
    Parisi.ST.Sm.Growth (Parisi.ST.Sm.slice Z θ f w σ) := by
  refine ⟨slice_measurable d L Z θ f hf w σ, |B| + 1, by positivity, fun y => ?_⟩
  set s : ℝ := ∑ i, |y i| with hs_def
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h1 : |B| + 1 ≤ (|B| + 1) * (1 + s) := by
    nlinarith [abs_nonneg B]
  have h2 := Real.add_one_le_exp ((|B| + 1) * (1 + s))
  have h3 : |Parisi.ST.Sm.slice Z θ f w σ y| ≤ |B| := by
    show |f (Parisi.ST.rot Z θ w y) σ| ≤ |B|
    exact (hB _ _).trans (le_abs_self B)
  show |Parisi.ST.Sm.slice Z θ f w σ y| ≤ Real.exp ((|B| + 1) * (1 + ∑ i, |y i|))
  rw [← hs_def]
  linarith [abs_nonneg B]

public theorem StSmSlice : Parisi.StSmSliceStatement := by
  intro d L Z θ f hf hb
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨|B|, stSmooth_bound d L Z θ f B hB⟩, fun w σ => ⟨?_, ?_⟩⟩
  · exact slice_growth d L Z θ f B hB hf w σ
  · have hmemLp : MemLp (Parisi.ST.Sm.slice Z θ f w σ) 2 (Parisi.ST.μ d L) := by
      refine MemLp.of_bound (slice_measurable d L Z θ f hf w σ).aestronglyMeasurable |B|
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs]
      exact (hB _ _).trans (le_abs_self B)
    exact hmemLp.integrable_sq

end Parisi.SingleTransfer.Proofs
