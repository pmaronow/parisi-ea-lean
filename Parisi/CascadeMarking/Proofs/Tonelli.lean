module
public import Parisi.CascadeMarking.Statements.Moments

open MeasureTheory Parisi.Cascade Parisi.CascadeMarking
open scoped ENNReal

namespace Parisi.CascadeMarking.Proofs

private lemma fiber_lintegral_eq {r : ℕ} {T : Type} [MeasurableSpace T]
    (ν : Fin r → Law T) (X : (Fin r → T) → ℝ) (hX : Measurable X)
    (hmp : ∀ α : Branches r, MeasurePreserving (pathMarks α) (markLaw ν).toMeasure
      (Measure.pi fun i => (ν i).toMeasure))
    (w : Law (Branches r)) :
    ∫⁻ m, mass X (w, m) ∂(markLaw ν).toMeasure =
      ∫⁻ y, ENNReal.ofReal (Real.exp (X y)) ∂(Measure.pi fun i => (ν i).toMeasure) := by
  have hg : Measurable (fun y : Fin r → T => ENNReal.ofReal (Real.exp (X y))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hX)
  have hfib : ∀ α : Branches r,
      ∫⁻ m, ENNReal.ofReal (Real.exp (X (pathMarks α m))) ∂(markLaw ν).toMeasure =
        ∫⁻ y, ENNReal.ofReal (Real.exp (X y)) ∂(Measure.pi fun i => (ν i).toMeasure) :=
    fun α => (hmp α).lintegral_comp hg
  have hmeas : ∀ α : Branches r,
      Measurable (fun m : Marks r T => ENNReal.ofReal (Real.exp (X (pathMarks α m)))) :=
    fun α => hg.comp (hmp α).measurable
  have h1 : ∀ m : Marks r T, mass X (w, m) =
      ∑' α, ENNReal.ofReal (Real.exp (X (pathMarks α m))) * w.toMeasure {α} := by
    intro m
    unfold mass
    rw [lintegral_countable' (μ := w.toMeasure)]
  have h2 : ∫⁻ _α, (1 : ℝ≥0∞) ∂w.toMeasure = ∑' α, w.toMeasure {α} := by
    rw [lintegral_countable' (μ := w.toMeasure)]
    simp only [one_mul]
  calc ∫⁻ m, mass X (w, m) ∂(markLaw ν).toMeasure
      = ∫⁻ m, ∑' α, ENNReal.ofReal (Real.exp (X (pathMarks α m))) * w.toMeasure {α}
          ∂(markLaw ν).toMeasure := lintegral_congr fun m => h1 m
    _ = ∑' α, ∫⁻ m, ENNReal.ofReal (Real.exp (X (pathMarks α m))) * w.toMeasure {α}
          ∂(markLaw ν).toMeasure :=
        lintegral_tsum fun α => ((hmeas α).mul_const _).aemeasurable
    _ = ∑' α, (∫⁻ y, ENNReal.ofReal (Real.exp (X y)) ∂(Measure.pi fun i => (ν i).toMeasure))
          * w.toMeasure {α} := by
        refine tsum_congr fun α => ?_
        rw [lintegral_mul_const _ (hmeas α), hfib α]
    _ = (∫⁻ y, ENNReal.ofReal (Real.exp (X y)) ∂(Measure.pi fun i => (ν i).toMeasure))
          * ∑' α, w.toMeasure {α} := ENNReal.tsum_mul_left
    _ = (∫⁻ y, ENNReal.ofReal (Real.exp (X y)) ∂(Measure.pi fun i => (ν i).toMeasure))
          * 1 := by
        rw [← h2, lintegral_one, measure_univ]
    _ = ∫⁻ y, ENNReal.ofReal (Real.exp (X y)) ∂(Measure.pi fun i => (ν i).toMeasure) :=
        mul_one _

private lemma path_lintegral_ne_top {r : ℕ} {T : Type} [MeasurableSpace T]
    (ν : Fin r → Law T) (X : (Fin r → T) → ℝ)
    (hint : Integrable (fun y => Real.exp (X y)) (Measure.pi fun i => (ν i).toMeasure)) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (X y)) ∂(Measure.pi fun i => (ν i).toMeasure) ≠ ∞ :=
  ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos (X y)).le)).1
    hint.2).ne

public theorem Tonelli : Parisi.CascadeMarking.TonelliStatement := by
  intro r T _ W ν X hX hmass hmp hint
  have hfiber : ∀ w : Law (Branches r),
      ∫⁻ m, mass X (w, m) ∂(markLaw ν).toMeasure =
        ∫⁻ y, ENNReal.ofReal (Real.exp (X y)) ∂(Measure.pi fun i => (ν i).toMeasure) :=
    fun w => fiber_lintegral_eq ν X hX hmp w
  rw [lintegral_prod _ hmass.aemeasurable]
  simp only [hfiber]
  rw [lintegral_const, measure_univ, mul_one]
  exact path_lintegral_ne_top ν X hint

end Parisi.CascadeMarking.Proofs
