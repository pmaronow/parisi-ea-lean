module
public import Parisi.PinLikelihood.Statements.Factor

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi.PinLikelihood.Proofs
open Parisi Parisi.Spatial

private lemma treeLaw_isProbability (d : Dim) (L : Side) :
    IsProbabilityMeasure (treeLaw d L) := by
  unfold treeLaw Parisi.Cascade.markedLaw
  infer_instance

private lemma ambient_isProbability (d : Dim) (L : Side) :
    IsProbabilityMeasure (ambient d L) := by
  have := treeLaw_isProbability d L
  unfold ambient
  infer_instance

private lemma integrable_of_bounded {d : Dim} {L : Side} (F : Env d L → ℝ)
    (hF : Measurable F) (hbd : ∀ ω, |F ω| ≤ 1) :
    Integrable F (ambient d L) := by
  have := ambient_isProbability d L
  refine Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact hbd ω

private lemma plAverage_measurable {d : Dim} {L : Side} (F : Env d L → ℝ)
    (hF : Measurable F) : Measurable (plAverage F) := by
  have := treeLaw_isProbability d L
  have hs : StronglyMeasurable (fun z : Noise (Torus d L) =>
      ∫ τ, F (z, τ) ∂(treeLaw d L)) :=
    (hF.stronglyMeasurable).integral_prod_right'
  exact hs.measurable

private lemma plAverage_bound {d : Dim} {L : Side} (F : Env d L → ℝ)
    (hbd : ∀ ω, |F ω| ≤ 1) (z : Noise (Torus d L)) : |plAverage F z| ≤ 1 := by
  have := treeLaw_isProbability d L
  have h : ‖∫ τ, F (z, τ) ∂(treeLaw d L)‖ ≤ 1 * (treeLaw d L).real Set.univ :=
    norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun τ => by
        rw [Real.norm_eq_abs]
        exact hbd (z, τ))
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

theorem plTreeTest : Parisi.plTreeTestStatement := by
  intro d L F hF hbd
  have hint := integrable_of_bounded F hF hbd
  refine ⟨plAverage_measurable F hF, plAverage_bound F hbd, ?_⟩
  have := treeLaw_isProbability d L
  have hint' : Integrable F ((iid (Features (Torus d L))).toMeasure.prod (treeLaw d L)) := hint
  rw [ambient, integral_prod F hint']
  rfl

end Parisi.PinLikelihood.Proofs
