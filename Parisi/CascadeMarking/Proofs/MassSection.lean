module
public import Parisi.CascadeMarking.Statements.Moments

namespace Parisi.CascadeMarking.Proofs

open MeasureTheory
open scoped ENNReal
open Parisi.Cascade Parisi.CascadeMarking

variable {r : ℕ} {T : Type}

private lemma measurable_pathMarks [MeasurableSpace T] (α : Branches r) :
    Measurable (pathMarks α : Marks r T → (Fin r → T)) := by
  refine Measurable.of_eval fun i => ?_
  exact (measurable_pi_apply (child α i)).comp (measurable_pi_apply i)

private lemma measurable_expPath [MeasurableSpace T] {X : (Fin r → T) → ℝ}
    (hX : Measurable X) (α : Branches r) :
    Measurable (fun p : ProbabilityMeasure (Branches r) × Marks r T =>
      ENNReal.ofReal (Real.exp (X (pathMarks α p.2)))) :=
  (hX.comp ((measurable_pathMarks α).comp measurable_snd)).exp.ennreal_ofReal

private lemma measurable_singletonMass [MeasurableSpace T] (α : Branches r) :
    Measurable (fun p : ProbabilityMeasure (Branches r) × Marks r T =>
      p.1.toMeasure {α}) :=
  (Measure.measurable_coe (measurableSet_singleton α)).comp
    (measurable_subtype_coe.comp measurable_fst)

private lemma mass_eq_tsum (X : (Fin r → T) → ℝ)
    (p : ProbabilityMeasure (Branches r) × Marks r T) :
    mass X p = ∑' α, ENNReal.ofReal (Real.exp (X (pathMarks α p.2))) * p.1.toMeasure {α} := by
  unfold mass
  exact lintegral_countable' _

private lemma mass_measurable [MeasurableSpace T] {X : (Fin r → T) → ℝ} (hX : Measurable X) :
    Measurable (mass X) := by
  have hfun : mass X = fun p : ProbabilityMeasure (Branches r) × Marks r T =>
      ∑' α, ENNReal.ofReal (Real.exp (X (pathMarks α p.2))) * p.1.toMeasure {α} :=
    funext (mass_eq_tsum X)
  rw [hfun]
  exact Measurable.tsum fun α =>
    (measurable_expPath hX α).mul (measurable_singletonMass α)

private lemma markedSum_eq_toReal (X : (Fin r → T) → ℝ)
    (p : ProbabilityMeasure (Branches r) × Marks r T) :
    markedSum X p.1 p.2 = (mass X p).toReal := by
  unfold markedSum mass
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun α => (Real.exp_pos _).le)
    (measurable_of_countable _).aestronglyMeasurable

private lemma mass_pos (X : (Fin r → T) → ℝ)
    (p : ProbabilityMeasure (Branches r) × Marks r T) :
    0 < mass X p := by
  have : IsProbabilityMeasure p.1.toMeasure := p.1.2
  unfold mass
  rw [lintegral_pos_iff_support (measurable_of_countable _)]
  have hsupp : Function.support
      (fun α : Branches r => ENNReal.ofReal (Real.exp (X (pathMarks α p.2)))) = Set.univ := by
    ext α
    simp [Function.mem_support, ENNReal.ofReal_eq_zero, Real.exp_pos]
  rw [hsupp, measure_univ]
  exact one_pos

private lemma good_of_mass_lt_top {X : (Fin r → T) → ℝ}
    (p : ProbabilityMeasure (Branches r) × Marks r T) (h : mass X p < ∞) :
    GoodSection X p := by
  unfold GoodSection
  refine ⟨?_, ?_⟩
  · refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun α => (Real.exp_pos _).le)).2 h
  · rw [markedSum_eq_toReal]
    exact ENNReal.toReal_pos (mass_pos X p).ne' h.ne

public theorem MassSection : Parisi.CascadeMarking.MassSectionStatement := by
  intro r T _ X hX
  exact ⟨mass_measurable hX, fun p =>
    ⟨markedSum_eq_toReal X p, fun h => good_of_mass_lt_top p h⟩⟩

end Parisi.CascadeMarking.Proofs
