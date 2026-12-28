module
public import Parisi.PinProducts.Statements.Numerator

namespace Parisi.PinProducts.Proofs

open MeasureTheory ProbabilityTheory
open scoped Classical
open Parisi

private lemma cond_measureReal_apply {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {s t : Set Ω} (ht : MeasurableSet t) :
    (ProbabilityTheory.cond μ s).real t = μ.real (s ∩ t) / μ.real s := by
  simp only [measureReal_def]
  rw [cond_apply' ht, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

public theorem PPNCondition : Parisi.PPNConditionStatement := by
  unfold Parisi.PPNConditionStatement
  intro d L B H hneg hH σ
  have hZ : 0 < Parisi.partition H :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => true, Finset.mem_univ _⟩
  have hall : (fun _ => true : Parisi.Spin (Parisi.Torus d L)) ∈ Parisi.pinEvent B := by
    simp [Parisi.pinEvent]
  have hZP : 0 < ∑ ρ, if ρ ∈ Parisi.pinEvent B then Real.exp (H ρ) else 0 := by
    refine Finset.sum_pos' ?_ ⟨fun _ => true, Finset.mem_univ _, ?_⟩
    · intro ρ _
      split_ifs <;> positivity
    · simp [hall, Real.exp_pos]
  have hPos : (boltzmann H).toMeasure (Parisi.pinEvent B) ≠ 0 := by
    intro h0
    have h1 : (boltzmann H).toMeasure.real (Parisi.pinEvent B) = 0 := by
      simp [measureReal_def, h0]
    rw [hH (Parisi.pinEvent B)] at h1
    have h2 : 0 < (∑ ρ, if ρ ∈ Parisi.pinEvent B then Real.exp (H ρ) else 0) /
        Parisi.partition H := div_pos hZP hZ
    linarith
  have hneg' : (∑ ρ, if Parisi.PP.negatives B ρ = ∅ then Real.exp (H ρ) else 0) =
      ∑ ρ, if ρ ∈ Parisi.pinEvent B then Real.exp (H ρ) else 0 := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases h : ρ ∈ Parisi.pinEvent B <;> simp [h, hneg]
  have hpin : Parisi.pinned (boltzmann H) B =
      ⟨ProbabilityTheory.cond (boltzmann H).toMeasure (Parisi.pinEvent B),
        cond_isProbabilityMeasure hPos⟩ := by
    unfold Parisi.pinned
    simp only [hPos, ↓reduceDIte]
    rfl
  unfold Parisi.PP.mass Parisi.PP.atom
  rw [hpin, hneg']
  show (ProbabilityTheory.cond (boltzmann H).toMeasure (Parisi.pinEvent B)).real {σ} = _
  rw [cond_measureReal_apply _ (measurableSet_singleton σ),
    hH (Parisi.pinEvent B ∩ {σ}), hH (Parisi.pinEvent B)]
  have hZne : Parisi.partition H ≠ 0 := hZ.ne'
  have hZPne := hZP.ne'
  by_cases hσ : σ ∈ Parisi.pinEvent B
  · rw [Set.inter_singleton_of_mem hσ, Finset.sum_eq_single σ]
    · simp only [Set.mem_singleton_iff, ↓reduceIte, hσ]
      field_simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ σ) h
  · rw [Set.inter_singleton_of_notMem hσ]
    simp only [hσ, ↓reduceIte, Set.mem_empty_iff_false, Finset.sum_const_zero, zero_div]

end Parisi.PinProducts.Proofs
