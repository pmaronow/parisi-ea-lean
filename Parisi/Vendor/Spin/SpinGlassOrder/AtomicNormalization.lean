-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace SpinGlass

open MeasureTheory Set
open scoped BigOperators Classical ENNReal NNReal

noncomputable section

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]

def finiteDiracAtom (x : Ω) : FiniteMeasure Ω := ⟨Measure.dirac x, inferInstance⟩

def atomicMeasure (w : I → ℝ≥0) (locations : I → Ω) : FiniteMeasure Ω :=
  ∑ i, w i • finiteDiracAtom (locations i)

theorem atomicMeasure_apply (w : I → ℝ≥0) (locations : I → Ω) (A : Set Ω) (hA : MeasurableSet A) :
    (atomicMeasure w locations : Measure Ω) A =
      ∑ i, (w i : ℝ≥0∞) * A.indicator (fun _ => (1 : ℝ≥0∞)) (locations i) := by
  simp only [atomicMeasure, FiniteMeasure.toMeasure_sum, Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, Measure.nnreal_smul_coe_apply]
  change (w i : ℝ≥0∞) * Measure.dirac (locations i) A = _
  rw [Measure.dirac_apply' _ hA]
  rfl

theorem atomicMeasure_mass (w : I → ℝ≥0) (locations : I → Ω) :
    (atomicMeasure w locations).mass = ∑ i, w i := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass, atomicMeasure_apply w locations univ MeasurableSet.univ,
    ENNReal.ofNNReal_finsetSum]
  simp

variable [Nonempty Ω]

theorem normalize_atomicMeasure_apply (w : I → ℝ≥0) (locations : I → Ω) (hw : ∑ i, w i ≠ 0)
    (A : Set Ω) (hA : MeasurableSet A) :
    ((atomicMeasure w locations).normalize : Measure Ω) A =
      (∑ i, (w i : ℝ≥0∞))⁻¹ *
        ∑ i, (w i : ℝ≥0∞) * A.indicator (fun _ => (1 : ℝ≥0∞)) (locations i) := by
  let μ := atomicMeasure w locations
  have hmass : μ.mass = ∑ i, w i := atomicMeasure_mass w locations
  have hμ : μ.mass ≠ 0 := hmass ▸ hw
  have hn : μ ≠ 0 := μ.mass_nonzero_iff.mp hμ
  change (μ.normalize : Measure Ω) A = _
  rw [μ.toMeasure_normalize_eq_of_nonzero hn, Measure.coe_nnreal_smul_apply,
    ENNReal.coe_inv hμ, hmass, ENNReal.ofNNReal_finsetSum,
    atomicMeasure_apply w locations A hA]

theorem normalize_atomicMeasure_apply_real (w : I → ℝ≥0) (locations : I → Ω) (hw : ∑ i, w i ≠ 0)
    (A : Set Ω) (hA : MeasurableSet A) :
    (((atomicMeasure w locations).normalize : Measure Ω) A).toReal =
      (∑ i, A.indicator (fun _ => (1 : ℝ)) (locations i) * (w i : ℝ)) / (∑ i, (w i : ℝ)) := by
  rw [normalize_atomicMeasure_apply w locations hw A hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul, ENNReal.toReal_sum (by simp)]
  have hFinite (i : I) : (w i : ℝ≥0∞) * A.indicator (fun _ => (1 : ℝ≥0∞)) (locations i) ≠ ∞ := by
    by_cases hi : locations i ∈ A <;> simp [hi]
  rw [ENNReal.toReal_sum (fun i _ => hFinite i)]
  simp only [ENNReal.coe_toReal]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : locations i ∈ A <;> simp [hi]

end

end SpinGlass
