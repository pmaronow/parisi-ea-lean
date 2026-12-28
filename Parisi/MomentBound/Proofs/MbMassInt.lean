module
public import Parisi.MomentBound.Statements.Law

namespace Parisi.MomentBound.Proofs

open MeasureTheory

private lemma singleton_real_measurable {T : Type} [MeasurableSpace T]
    [MeasurableSingletonClass T] (x : T) :
    Measurable (fun μ : ProbabilityMeasure T => (μ : Measure T).real {x}) := by
  have h1 : Measurable (fun μ : ProbabilityMeasure T => (μ : Measure T) {x}) :=
    (Measure.measurable_coe (measurableSet_singleton x)).comp measurable_subtype_coe
  simp only [measureReal_def]
  exact ENNReal.measurable_toReal.comp h1

private lemma real_mass_mem_unit {T : Type} [MeasurableSpace T] (μ : ProbabilityMeasure T)
    (s : Set T) : 0 ≤ (μ : Measure T).real s ∧ (μ : Measure T).real s ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

private lemma ambient_isFinite (d : Dim) (L : Side) :
    IsFiniteMeasure (Parisi.Spatial.ambient d L) := by
  unfold Parisi.Spatial.ambient Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

public theorem MbMassInt : Parisi.MbMassIntStatement := by
  intro d L G hG q
  have _hfin := ambient_isFinite d L
  have hf1 : Measurable (fun ω => (G ω : Measure (Spin (Torus d L))).real {q.1}) :=
    (singleton_real_measurable q.1).comp hG
  have hf2 : Measurable (fun ω => (G ω : Measure (Spin (Torus d L))).real {q.2}) :=
    (singleton_real_measurable q.2).comp hG
  have hmeas : Measurable (fun ω => Parisi.mbMass (G ω) q) := hf1.mul hf2
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  obtain ⟨a0, a1⟩ := real_mass_mem_unit (G ω) {q.1}
  obtain ⟨b0, b1⟩ := real_mass_mem_unit (G ω) {q.2}
  have hm : Parisi.mbMass (G ω) q =
      (G ω : Measure (Spin (Torus d L))).real {q.1} *
        (G ω : Measure (Spin (Torus d L))).real {q.2} := rfl
  rw [hm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg a0 b0)]
  nlinarith

end Parisi.MomentBound.Proofs
