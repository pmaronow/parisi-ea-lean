module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Parisi Parisi.Spatial Parisi.ST

private theorem roTree_bound (p : Parameters) (s : ℝ) {d : Dim} {L : Side}
    (f : Obs d L) (B : ℝ) (hB : ∀ w σ, |f w σ| ≤ B)
    (hprob : ∀ e : Env d L, roProb (wt p s e)) (e : Env d L) :
    |∑ σ, wt p s e σ * f e.1 σ| ≤ B := by
  obtain ⟨hpos, hsum⟩ := hprob e
  calc |∑ σ, wt p s e σ * f e.1 σ| ≤ ∑ σ, |wt p s e σ * f e.1 σ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, wt p s e σ * B := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul, abs_of_pos (hpos σ)]
        exact mul_le_mul_of_nonneg_left (hB e.1 σ) (hpos σ).le
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

private theorem roTree_meas (p : Parameters) (s : ℝ) {d : Dim} {L : Side}
    (f : Obs d L) (hw : ∀ σ, Measurable (fun e : Env d L => wt p s e σ))
    (hmeas : ∀ σ, Measurable fun w => f w σ) :
    Measurable (fun e : Env d L => ∑ σ, wt p s e σ * f e.1 σ) := by
  refine Finset.measurable_sum _ fun σ _ => ?_
  exact (hw σ).mul ((hmeas σ).comp measurable_fst)

public theorem StRoTree : Parisi.StRoTreeStatement := by
  intro p d L s f hw hprob hmeas hbdd
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ w σ, |f w σ| ≤ B := hbdd
  have : IsProbabilityMeasure (μ d L) := by
    unfold μ
    infer_instance
  have : IsProbabilityMeasure (treeLaw d L) := by
    unfold treeLaw Parisi.Cascade.markedLaw
    infer_instance
  have hG : Integrable (fun e : Env d L => ∑ σ, wt p s e σ * f e.1 σ)
      ((μ d L).prod (treeLaw d L)) :=
    Integrable.of_bound (roTree_meas p s f hw hmeas).aestronglyMeasurable B
      (ae_of_all _ fun e => by
        rw [Real.norm_eq_abs]
        exact roTree_bound p s f B hB hprob e)
  have hamb : avg p s f =
      ∫ e, ∑ σ, wt p s e σ * f e.1 σ ∂((μ d L).prod (treeLaw d L)) := rfl
  constructor
  · exact hG.integral_prod_right
  · rw [hamb]
    exact integral_prod_symm _ hG

end Parisi.SingleTransfer.Proofs
