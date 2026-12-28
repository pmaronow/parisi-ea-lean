module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private instance isProb_st_mu {d : Parisi.Dim} {L : Parisi.Side} :
    IsProbabilityMeasure (Parisi.ST.μ d L) := by
  unfold Parisi.ST.μ
  infer_instance

private theorem measurable_rot_pair {d : Parisi.Dim} {L : Parisi.Side}
    (Z : Finset (Parisi.ST.Col d L)) (u : ℝ) :
    Measurable (fun q : Parisi.ST.W d L × Parisi.ST.W d L => Parisi.ST.rot Z u q.1 q.2) := by
  refine Measurable.of_eval (fun i => ?_)
  have h1 : Measurable (fun q : Parisi.ST.W d L × Parisi.ST.W d L => q.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h2 : Measurable (fun q : Parisi.ST.W d L × Parisi.ST.W d L => q.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  by_cases h : i ∈ Z
  · have hi : Measurable (fun q : Parisi.ST.W d L × Parisi.ST.W d L =>
        Real.cos u * q.1 i + Real.sin u * q.2 i) :=
      (h1.const_mul _).add (h2.const_mul _)
    simpa [Parisi.ST.rot, h] using hi
  · simpa [Parisi.ST.rot, h] using h1

private theorem measurable_slice {d : Parisi.Dim} {L : Parisi.Side}
    (Z : Finset (Parisi.ST.Col d L)) (u : ℝ) (f : Parisi.ST.Obs d L)
    (hf : Measurable (Function.uncurry f)) (σ : Parisi.ST.X d L) :
    Measurable (fun q : Parisi.ST.W d L × Parisi.ST.W d L => f (Parisi.ST.rot Z u q.1 q.2) σ) :=
  hf.comp ((measurable_rot_pair Z u).prodMk measurable_const)

private theorem measurable_smooth {d : Parisi.Dim} {L : Parisi.Side}
    (Z : Finset (Parisi.ST.Col d L)) (u : ℝ) (f : Parisi.ST.Obs d L)
    (hf : Measurable (Function.uncurry f)) (σ : Parisi.ST.X d L) :
    Measurable (fun w => Parisi.ST.stSmooth Z u f w σ) := by
  have hs : StronglyMeasurable
      (fun q : Parisi.ST.W d L × Parisi.ST.W d L => f (Parisi.ST.rot Z u q.1 q.2) σ) :=
    (measurable_slice Z u f hf σ).stronglyMeasurable
  exact (hs.integral_prod_right').measurable

private theorem bdd_smooth {d : Parisi.Dim} {L : Parisi.Side}
    (Z : Finset (Parisi.ST.Col d L)) (u : ℝ) (f : Parisi.ST.Obs d L) (B : ℝ)
    (hB : ∀ w σ, |f w σ| ≤ B) (w : Parisi.ST.W d L) (σ : Parisi.ST.X d L) :
    |Parisi.ST.stSmooth Z u f w σ| ≤ B := by
  unfold Parisi.ST.stSmooth
  have h := norm_integral_le_of_norm_le_const
    (μ := Parisi.ST.μ d L) (f := fun y => f (Parisi.ST.rot Z u w y) σ) (C := B)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hB _ _)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

public theorem StRoSmooth : Parisi.StRoSmoothStatement := by
  intro d L Z u f hf hbdd
  refine ⟨fun σ => measurable_smooth Z u f hf σ, ?_⟩
  obtain ⟨B, hB⟩ := hbdd
  exact ⟨B, fun w σ => bdd_smooth Z u f B hB w σ⟩

end Parisi.SingleTransfer.Proofs
