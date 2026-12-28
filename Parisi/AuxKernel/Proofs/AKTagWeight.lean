module
public import Parisi.AuxKernel.Statements.Labels
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.ChildLabel

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Parisi.AuxKernel.Proofs
open Parisi.Cascade OAI.IsingPerceptron

private lemma labeledLeafMass_univ_eq_totalMass {r : ℕ} (m : Fin r → ℝ) (ω : Forest r)
    (hbij : Function.Bijective (akTag r))
    (hleaf : ∀ α, leafMass m ω α = labeledLeafWeight r (akPack r ω) (akTag r α)) :
    labeledLeafMass r (akPack r ω) univ = totalMass m ω := by
  have h1 : labeledLeafMass r (akPack r ω) univ =
      ∑' v, labeledLeafWeight r (akPack r ω) v := by
    rw [labeledLeafMass_univ, rawTreeTotal_labeled_eq]
  have h2 : totalMass m ω = ∑' α, labeledLeafWeight r (akPack r ω) (akTag r α) :=
    tsum_congr hleaf
  rw [h1, h2]
  exact (Equiv.ofBijective (akTag r) hbij).tsum_eq (labeledLeafWeight r (akPack r ω)) |>.symm

private lemma labeledLeafMass_singleton_eq (r : ℕ) (ω : LabeledTree r) (v : LabeledLeaf r) :
    labeledLeafMass r ω {v} = labeledLeafWeight r ω v := by
  rw [labeledLeafMass, withDensity_apply _ (measurableSet_singleton v), lintegral_singleton,
    Measure.count_singleton, mul_one]

private lemma labeledLeafLaw_singleton_eq (r : ℕ) (ω : LabeledTree r) (T : ℝ≥0∞)
    (hT : labeledLeafMass r ω univ = T) (h0 : 0 < T) (h1 : T < ∞) (v : LabeledLeaf r) :
    labeledLeafLaw r ω {v} = T⁻¹ * labeledLeafWeight r ω v := by
  unfold labeledLeafLaw normalizeMass
  have hc : 0 < labeledLeafMass r ω univ ∧ labeledLeafMass r ω univ < ∞ := by
    rw [hT]
    exact ⟨h0, h1⟩
  simp only [hc.1, hc.2, true_and, ↓reduceIte]
  rw [hT, Measure.smul_apply, smul_eq_mul, labeledLeafMass_singleton_eq]

public theorem AKTagWeight : Parisi.AKTagWeightStatement := by
  unfold Parisi.AKTagWeightStatement
  intro r m ω hbij hleaf hpos hfin hw
  have hT := labeledLeafMass_univ_eq_totalMass m ω hbij hleaf
  refine ⟨measurable_of_countable _, ?_⟩
  apply Measure.ext_of_singleton
  intro v
  obtain ⟨α, rfl⟩ := hbij.2 v
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : Parisi.akTag r ⁻¹' {Parisi.akTag r α} = {α} := by
    ext β
    simp [hbij.1.eq_iff]
  rw [hpre, hw α, labeledLeafLaw_singleton_eq r (akPack r ω) (totalMass m ω) hT hpos hfin,
    hleaf α, div_eq_mul_inv, mul_comm]

end Parisi.AuxKernel.Proofs
