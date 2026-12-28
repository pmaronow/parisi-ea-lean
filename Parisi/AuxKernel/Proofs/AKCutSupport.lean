module
public import Parisi.AuxKernel.Statements.Cuts

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory Filter Set

private lemma akBox_measurableSet (r n : ℕ) : MeasurableSet (Parisi.akBox r n) := by
  have h : Parisi.akBox r n = ⋂ i : Fin r, (fun α : Cascade.Branches r => α i) ⁻¹' Iio n := by
    ext α
    simp [Parisi.akBox]
  rw [h]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Iio

private lemma akCut_dirac_ae (r n : ℕ) :
    ∀ᵐ α ∂(diracProba (fun _ : Fin r => (0 : ℕ))).toMeasure,
      α ∈ insert (fun _ : Fin r => (0 : ℕ)) (Parisi.akBox r n) := by
  have h : (diracProba (fun _ : Fin r => (0 : ℕ))).toMeasure
      = Measure.dirac (fun _ : Fin r => (0 : ℕ)) := rfl
  rw [h, ae_dirac_eq]
  exact Filter.eventually_pure.2 (Set.mem_insert _ _)

private lemma akCut_cond_ae (r n : ℕ) (μ : Measure (Cascade.Branches r)) :
    ∀ᵐ α ∂(ProbabilityTheory.cond μ (Parisi.akBox r n)),
      α ∈ insert (fun _ : Fin r => (0 : ℕ)) (Parisi.akBox r n) := by
  filter_upwards [ae_cond_mem (akBox_measurableSet r n)] with α hα
  exact Set.mem_insert_of_mem _ hα

private lemma akCut_zero (r n : ℕ) (w : Law (Cascade.Branches r))
    (h : w.toMeasure (Parisi.akBox r n) = 0) :
    Parisi.akCut w n = diracProba (fun _ : Fin r => (0 : ℕ)) := by
  simp only [Parisi.akCut, h, reduceDIte]

private lemma akCut_pos (r n : ℕ) (w : Law (Cascade.Branches r))
    (h : ¬ w.toMeasure (Parisi.akBox r n) = 0) :
    (Parisi.akCut w n).toMeasure = ProbabilityTheory.cond w.toMeasure (Parisi.akBox r n) := by
  simp only [Parisi.akCut, h, reduceDIte]
  rfl

public theorem AKCutSupport : Parisi.AKCutSupportStatement := by
  intro r n w
  by_cases h : w.toMeasure (Parisi.akBox r n) = 0
  · rw [akCut_zero r n w h]
    exact akCut_dirac_ae r n
  · rw [akCut_pos r n w h]
    exact akCut_cond_ae r n w.toMeasure

end Parisi.AuxKernel.Proofs
