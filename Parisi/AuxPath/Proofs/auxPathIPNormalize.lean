module
public import Parisi.AuxPath.Statements.IPIndex

namespace Parisi.AuxPath.Proofs

open MeasureTheory
open scoped ENNReal
open Parisi.AuxPath.IP
open OAI.IsingPerceptron

private theorem ipn_leafMass_singleton (n : ℕ) (ω : LabeledTree n) (v : LabeledLeaf n) :
    labeledLeafMass n ω {v} = labeledLeafWeight n ω v := by
  rw [labeledLeafMass, withDensity_apply _ (measurableSet_singleton v),
    lintegral_singleton, Measure.count_singleton, mul_one]

private theorem ipn_leafLaw_singleton (n : ℕ) (ω : LabeledTree n) (v : LabeledLeaf n)
    (h0 : 0 < rawTreeTotal n (labeledTreeForget n ω))
    (h1 : rawTreeTotal n (labeledTreeForget n ω) < ∞) :
    labeledLeafLaw n ω {v} =
      (rawTreeTotal n (labeledTreeForget n ω))⁻¹ * labeledLeafWeight n ω v := by
  have hc : 0 < labeledLeafMass n ω Set.univ ∧ labeledLeafMass n ω Set.univ < ∞ := by
    rw [labeledLeafMass_univ]
    exact ⟨h0, h1⟩
  unfold labeledLeafLaw normalizeMass
  split_ifs
  rw [Measure.smul_apply, smul_eq_mul, ipn_leafMass_singleton, labeledLeafMass_univ]

public theorem auxPathIPNormalize : Parisi.auxPathIPNormalizeStatement := by
  unfold Parisi.auxPathIPNormalizeStatement
  intro hlab n m w
  unfold Parisi.auxPathIPLabelsStatement at hlab
  obtain ⟨hb, hw⟩ := hlab n
  intro T hT0 hTi
  have hT0' : 0 < rawTreeTotal n (labeledTreeForget n (labelForest n w)) := hT0
  have hTi' : rawTreeTotal n (labeledTreeForget n (labelForest n w)) < ∞ := hTi

  let e : LabeledLeaf n ≃ Cascade.Branches n := Equiv.ofBijective (AuxPath.IP.decode n) hb
  have hTot : Cascade.totalMass m w = rawTreeTotal n (labeledTreeForget n (labelForest n w)) := by
    rw [rawTreeTotal_labeled_eq, Cascade.totalMass]
    calc ∑' α, Cascade.leafMass m w α
        = ∑' v, Cascade.leafMass m w (AuxPath.IP.decode n v) :=
          (Equiv.tsum_eq e (Cascade.leafMass m w)).symm
      _ = ∑' v, labeledLeafWeight n (labelForest n w) v :=
          tsum_congr fun v => (hw m w v).symm
  have hreg : Cascade.totalMass m w ≠ 0 ∧ Cascade.totalMass m w ≠ ∞ := by
    rw [hTot]
    exact ⟨hT0'.ne', hTi'.ne⟩
  have hS : ∑' x, Cascade.leafMass m w x =
      rawTreeTotal n (labeledTreeForget n (labelForest n w)) := hTot
  have hmeas : Measurable (AuxPath.IP.decode n) := measurable_of_countable _

  refine ProbabilityMeasure.toMeasure_injective ?_
  refine Measure.ext_of_singleton fun b => ?_
  obtain ⟨v0, hv0⟩ := hb.2 b
  have hpre : AuxPath.IP.decode n ⁻¹' {b} = {v0} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact hb.1 (h.trans hv0.symm)
    · intro h
      rw [h]
      exact hv0
  have hL : (AuxPath.IP.decodedWeights n (labelForest n w)).toMeasure {b}
      = labeledLeafLaw n (labelForest n w) {v0} := by
    change Measure.map (AuxPath.IP.decode n) (labeledLeafLaw n (labelForest n w)) {b} = _
    rw [Measure.map_apply hmeas (measurableSet_singleton b), hpre]
  have hreg' : (∑' x, Cascade.leafMass m w x) ≠ 0 ∧ (∑' x, Cascade.leafMass m w x) ≠ ∞ := hreg
  have hR : (Cascade.weights m w).toMeasure {b}
      = Cascade.leafMass m w b * (∑' x, Cascade.leafMass m w x)⁻¹ := by
    unfold Cascade.weights
    split_ifs
    change (PMF.normalize (Cascade.leafMass m w) hreg'.1 hreg'.2).toMeasure {b} = _
    rw [PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b), PMF.normalize_apply]
  rw [hL, hR, ipn_leafLaw_singleton n (labelForest n w) v0 hT0' hTi', hw m w v0, hv0, hS]
  exact mul_comm _ _

end Parisi.AuxPath.Proofs
