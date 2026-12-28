module
public import Parisi.AuxKernel.Statements.Kernel

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory Set
open scoped Classical

private lemma boltzmann_real_eq {V : Type} [Fintype V] [DecidableEq V] (H : Parisi.Spin V → ℝ)
    (hsing : ∀ σ, (Parisi.boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / Parisi.partition H)
    (S : Set (Parisi.Spin V)) :
    (Parisi.boltzmann H).toMeasure.real S =
      (∑ s, if s ∈ S then Real.exp (H s) else 0) / Parisi.partition H := by
  have hmeas : (Parisi.boltzmann H).toMeasure.real S =
      ∑ s ∈ Finset.univ.filter (fun s => s ∈ S), (Parisi.boltzmann H).toMeasure.real {s} := by
    rw [sum_measureReal_singleton]
    congr 1
    ext x
    simp
  rw [hmeas, Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hsing s]
  by_cases h : s ∈ S
  · simp [h]
  · simp [h]

private lemma pinned_real_singleton_eq {V : Type} [Fintype V] [DecidableEq V]
    (H : Parisi.Spin V → ℝ) (B : Finset V) (σ : Parisi.Spin V)
    (hpos : 0 < (Parisi.boltzmann H).toMeasure (Parisi.pinEvent B)) :
    (Parisi.pinned (Parisi.boltzmann H) B).toMeasure.real {σ} =
      (Parisi.boltzmann H).toMeasure.real (Parisi.pinEvent B ∩ {σ}) /
        (Parisi.boltzmann H).toMeasure.real (Parisi.pinEvent B) := by
  have h0 : ¬ ((Parisi.boltzmann H).toMeasure (Parisi.pinEvent B) = 0) := hpos.ne'
  have hpc : (Parisi.pinned (Parisi.boltzmann H) B).toMeasure =
      ProbabilityTheory.cond (Parisi.boltzmann H).toMeasure (Parisi.pinEvent B) := by
    unfold Parisi.pinned
    simp only [h0, ↓reduceDIte]
    rfl
  have hE : MeasurableSet (Parisi.pinEvent B) := (Set.toFinite _).measurableSet
  rw [hpc]
  simp only [measureReal_def]
  rw [ProbabilityTheory.cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

private lemma inter_singleton_real {V : Type} [Fintype V] [DecidableEq V]
    (H : Parisi.Spin V → ℝ) (B : Finset V) (σ : Parisi.Spin V)
    (hsing : ∀ σ, (Parisi.boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / Parisi.partition H) :
    (Parisi.boltzmann H).toMeasure.real (Parisi.pinEvent B ∩ {σ}) =
      (if σ ∈ Parisi.pinEvent B then Real.exp (H σ) else 0) / Parisi.partition H := by
  by_cases hσ : σ ∈ Parisi.pinEvent B
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hσ), hsing σ]
    simp [hσ]
  · rw [Set.inter_singleton_eq_empty.mpr hσ, measureReal_empty]
    simp [hσ]

public theorem AKPinnedAtom : Parisi.AKPinnedAtomStatement := by
  unfold Parisi.AKPinnedAtomStatement
  intro hK V _ _ H B σ
  unfold Parisi.Contracts.SpinKernelStatement at hK
  obtain ⟨hZ, _, hsing, _, hpin⟩ := hK.1 V H
  have hpos : 0 < (Parisi.boltzmann H).toMeasure (Parisi.pinEvent B) := (hpin B).1
  rw [pinned_real_singleton_eq H B σ hpos, inter_singleton_real H B σ hsing,
    boltzmann_real_eq H hsing (Parisi.pinEvent B)]
  exact div_div_div_cancel_right₀ hZ.ne' _ _

end Parisi.AuxKernel.Proofs
