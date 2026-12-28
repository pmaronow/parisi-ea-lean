module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory ProbabilityTheory Set
open scoped Classical
open Parisi Parisi.Contracts

private lemma real_measure_eq_sum_indicator {X : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] {E : Set X}
    (hE : MeasurableSet E) :
    μ.real E = ∑ x, μ.real {x} * E.indicator (1 : X → ℝ) x := by
  rw [← integral_indicator_one hE, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

private lemma allTrue_mem_pinEvent {d : Dim} {L : Side} (B : Finset (Torus d L)) :
    (fun _ => true : Spin (Torus d L)) ∈ pinEvent B := by
  intro x _
  rfl

private lemma xsWeight_nonneg {d : Dim} {L : Side} (B : Finset (Torus d L))
    (H : XsH d L) (c : XsSpin d L) : 0 ≤ xsWeight B H c := by
  unfold xsWeight
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private lemma xsZ_pos {d : Dim} {L : Side} (B : Finset (Torus d L)) (H : XsH d L) :
    0 < xsZ B H := by
  unfold xsZ
  refine Finset.sum_pos' (fun c _ => xsWeight_nonneg B H c)
    ⟨fun _ => true, Finset.mem_univ _, ?_⟩
  unfold xsWeight
  simp [allTrue_mem_pinEvent B, Real.exp_pos]

private lemma event_mass_eq {d : Dim} {L : Side} (B : Finset (Torus d L)) (H : XsH d L)
    (hsing : ∀ σ, (boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / partition H) :
    (boltzmann H).toMeasure.real (pinEvent B) = xsZ B H / partition H := by
  have hE : MeasurableSet (pinEvent B) := (Set.toFinite _).measurableSet
  rw [real_measure_eq_sum_indicator _ hE]
  unfold xsZ
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hsing x, Set.indicator_apply, xsWeight]
  split_ifs <;> simp

private lemma inter_singleton_mass {d : Dim} {L : Side} (B : Finset (Torus d L)) (H : XsH d L)
    (hsing : ∀ σ, (boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / partition H)
    (c : XsSpin d L) :
    (boltzmann H).toMeasure.real (pinEvent B ∩ {c}) = xsWeight B H c / partition H := by
  by_cases hc : c ∈ pinEvent B
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hc), hsing c]
    simp [xsWeight, hc]
  · rw [Set.inter_singleton_eq_empty.mpr hc, measureReal_empty]
    simp [xsWeight, hc]

private lemma xsCond_toMeasure {d : Dim} {L : Side} (B : Finset (Torus d L)) (H : XsH d L)
    (hpos : 0 < (boltzmann H).toMeasure (pinEvent B)) :
    (xsCond B H).toMeasure = ProbabilityTheory.cond (boltzmann H).toMeasure (pinEvent B) := by
  have h0 : ¬ ((boltzmann H).toMeasure (pinEvent B) = 0) := hpos.ne'
  unfold xsCond pinned
  simp only [h0, ↓reduceDIte]
  rfl

private lemma massLaw_of_kernel {d : Dim} {L : Side} (B : Finset (Torus d L)) (H : XsH d L)
    (hZ : 0 < partition H)
    (hsing : ∀ σ, (boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / partition H)
    (hpos : 0 < (boltzmann H).toMeasure (pinEvent B)) :
    0 < xsZ B H ∧ ∀ c, (xsCond B H).toMeasure.real {c} = xsQ B H c := by
  have hX : 0 < xsZ B H := xsZ_pos B H
  refine ⟨hX, fun c => ?_⟩
  have hE : MeasurableSet (pinEvent B) := (Set.toFinite _).measurableSet
  unfold xsQ
  rw [xsCond_toMeasure B H hpos, measureReal_def, cond_apply hE, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, event_mass_eq B H hsing,
    inter_singleton_mass B H hsing c]
  have hZne : partition H ≠ 0 := hZ.ne'
  have hXne : xsZ B H ≠ 0 := hX.ne'
  field_simp

public theorem XsWeights : Parisi.XsWeightsStatement := by
  unfold XsWeightsStatement xsMassLaw
  intro hK d L B H
  unfold Parisi.Contracts.SpinKernelStatement at hK
  obtain ⟨hZ, _, hsing, _, hpin⟩ := hK.1 (Torus d L) H
  exact massLaw_of_kernel B H hZ hsing (hpin B).1

end Parisi.ExchangeScore.Proofs
