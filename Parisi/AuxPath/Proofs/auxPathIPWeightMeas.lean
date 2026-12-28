module
public import Parisi.AuxPath.Statements.IPIndex

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma measurable_jump_cloud (j : ℕ) :
    Measurable (fun e : Parisi.Cascade.Cloud => Parisi.Cascade.jump e j) := by
  have h1 : Measurable (fun e : Parisi.Cascade.Cloud => (e (Nat.unpair j).1).1) :=
    measurable_fst.comp (measurable_pi_apply _)
  have h2 : Measurable (fun e : Parisi.Cascade.Cloud => (e (Nat.unpair j).1).2 (Nat.unpair j).2) :=
    (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply _))
  unfold Parisi.Cascade.jump
  dsimp only
  exact Measurable.ite (measurableSet_lt measurable_const h1)
    (ENNReal.measurable_ofReal.comp (h2.max measurable_const)) measurable_const

private lemma measurable_leafMass {r : ℕ} (m : Fin r → ℝ) (α : Parisi.Cascade.Branches r) :
    Measurable (fun ω : Parisi.Cascade.Forest r => Parisi.Cascade.leafMass m ω α) := by
  have h : ∀ i : Fin r, Measurable (fun ω : Parisi.Cascade.Forest r =>
      Parisi.Cascade.jump (ω i (Parisi.Cascade.parentPath α i)) (α i)) := fun i =>
    (measurable_jump_cloud (α i)).comp
      ((measurable_pi_apply (Parisi.Cascade.parentPath α i)).comp (measurable_pi_apply i))
  unfold Parisi.Cascade.leafMass
  exact Finset.measurable_prod Finset.univ (fun i _ => h i)

private lemma measurable_totalMass {r : ℕ} (m : Fin r → ℝ) :
    Measurable (fun ω : Parisi.Cascade.Forest r => Parisi.Cascade.totalMass m ω) :=
  Measurable.tsum (fun α => measurable_leafMass m α)

private lemma measurableSet_good {r : ℕ} (m : Fin r → ℝ) :
    MeasurableSet {ω : Parisi.Cascade.Forest r |
      Parisi.Cascade.totalMass m ω ≠ 0 ∧ Parisi.Cascade.totalMass m ω ≠ ∞} := by
  have hT := measurable_totalMass m
  exact ((hT (measurableSet_singleton (0 : ℝ≥0∞))).compl).inter
    ((hT (measurableSet_singleton (∞ : ℝ≥0∞))).compl)

private lemma weights_good_apply {r : ℕ} (m : Fin r → ℝ) (ω : Parisi.Cascade.Forest r)
    (hω : Parisi.Cascade.totalMass m ω ≠ 0 ∧ Parisi.Cascade.totalMass m ω ≠ ∞)
    (s : Set (Parisi.Cascade.Branches r)) (hs : MeasurableSet s) :
    (Parisi.Cascade.weights m ω : Measure (Parisi.Cascade.Branches r)) s =
      ∑' α, s.indicator (fun β => Parisi.Cascade.leafMass m ω β *
        (Parisi.Cascade.totalMass m ω)⁻¹) α := by
  unfold Parisi.Cascade.weights
  split_ifs
  rw [Measure.coe_toProbabilityMeasure, PMF.toMeasure_apply _ hs]
  rfl

private lemma weights_bad_apply {r : ℕ} (m : Fin r → ℝ) (ω : Parisi.Cascade.Forest r)
    (hω : ¬ (Parisi.Cascade.totalMass m ω ≠ 0 ∧ Parisi.Cascade.totalMass m ω ≠ ∞))
    (s : Set (Parisi.Cascade.Branches r)) :
    (Parisi.Cascade.weights m ω : Measure (Parisi.Cascade.Branches r)) s =
      (diracProba (fun _ : Fin r => (0 : ℕ)) : Measure (Parisi.Cascade.Branches r)) s := by
  unfold Parisi.Cascade.weights
  split_ifs
  rfl

private lemma measurable_weights_apply {r : ℕ} (m : Fin r → ℝ)
    (s : Set (Parisi.Cascade.Branches r)) (hs : MeasurableSet s) :
    Measurable (fun ω : Parisi.Cascade.Forest r =>
      (Parisi.Cascade.weights m ω : Measure (Parisi.Cascade.Branches r)) s) := by
  classical
  have hF : Measurable (fun ω : Parisi.Cascade.Forest r => ∑' α, s.indicator (fun β =>
      Parisi.Cascade.leafMass m ω β * (Parisi.Cascade.totalMass m ω)⁻¹) α) := by
    refine Measurable.tsum (fun α => ?_)
    by_cases hα : α ∈ s
    · simp only [Set.indicator_of_mem hα]
      exact (measurable_leafMass m α).mul (measurable_totalMass m).inv
    · simp only [Set.indicator_of_notMem hα]
      exact measurable_const
  have heq : (fun ω : Parisi.Cascade.Forest r =>
      (Parisi.Cascade.weights m ω : Measure (Parisi.Cascade.Branches r)) s) =
      Set.piecewise {ω : Parisi.Cascade.Forest r | Parisi.Cascade.totalMass m ω ≠ 0 ∧
          Parisi.Cascade.totalMass m ω ≠ ∞}
        (fun ω => ∑' α, s.indicator (fun β => Parisi.Cascade.leafMass m ω β *
          (Parisi.Cascade.totalMass m ω)⁻¹) α)
        (fun _ => (diracProba (fun _ : Fin r => (0 : ℕ)) :
          Measure (Parisi.Cascade.Branches r)) s) := by
    funext ω
    by_cases hω : Parisi.Cascade.totalMass m ω ≠ 0 ∧ Parisi.Cascade.totalMass m ω ≠ ∞
    · have hmem : ω ∈ {ω : Parisi.Cascade.Forest r | Parisi.Cascade.totalMass m ω ≠ 0 ∧
          Parisi.Cascade.totalMass m ω ≠ ∞} := hω
      rw [Set.piecewise_eq_of_mem (hi := hmem), weights_good_apply m ω hω s hs]
    · have hmem : ω ∉ {ω : Parisi.Cascade.Forest r | Parisi.Cascade.totalMass m ω ≠ 0 ∧
          Parisi.Cascade.totalMass m ω ≠ ∞} := hω
      rw [Set.piecewise_eq_of_notMem (hi := hmem), weights_bad_apply m ω hω s]
  rw [heq]
  exact Measurable.piecewise (measurableSet_good m) hF measurable_const

private lemma measurable_weights {r : ℕ} (m : Fin r → ℝ) :
    Measurable (Parisi.Cascade.weights m) := by
  have h : Measurable (fun ω : Parisi.Cascade.Forest r =>
      (Parisi.Cascade.weights m ω : Measure (Parisi.Cascade.Branches r))) :=
    Measure.measurable_of_measurable_coe _ (fun s hs => measurable_weights_apply m s hs)
  exact h.subtype_mk

private lemma measurable_decodedWeights (n : ℕ) :
    Measurable (Parisi.AuxPath.IP.decodedWeights n) := by
  have hd : Measurable (Parisi.AuxPath.IP.decode n) := measurable_of_countable _
  have h : Measurable (fun w : OAI.IsingPerceptron.LabeledTree n =>
      (Parisi.AuxPath.IP.decodedWeights n w : Measure (Parisi.Cascade.Branches n))) := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    have hpre : MeasurableSet (Parisi.AuxPath.IP.decode n ⁻¹' s) := hd hs
    have heq : (fun w : OAI.IsingPerceptron.LabeledTree n =>
        (Parisi.AuxPath.IP.decodedWeights n w : Measure (Parisi.Cascade.Branches n)) s) =
        fun w => OAI.IsingPerceptron.labeledLeafLaw n w (Parisi.AuxPath.IP.decode n ⁻¹' s) := by
      funext w
      exact Measure.map_apply hd hs
    rw [heq]
    exact (Measure.measurable_coe hpre).comp (OAI.IsingPerceptron.measurable_labeledLeafLaw n)
  exact h.subtype_mk

public theorem auxPathIPWeightMeas : Parisi.auxPathIPWeightMeasStatement := by
  unfold Parisi.auxPathIPWeightMeasStatement
  intro n m
  exact ⟨measurable_weights m, measurable_decodedWeights n⟩

end Parisi.AuxPath.Proofs
