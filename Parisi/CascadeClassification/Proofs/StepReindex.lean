module
public import Parisi.CascadeClassification.Statements.Approximation
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.JointShapes
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.ArrayGeometry

namespace Parisi.CascadeClassification.Proofs

open MeasureTheory
open OAI.IsingPerceptron

private lemma stepReindex_toMeasure (n : ℕ) (q : ℝ → ℝ) :
    (Parisi.CascadeClassification.jointStep q n).toMeasure =
      (cascadeReplicaLaw n (uniformExponent n)).map
        (fun σ => compactScalarArray (diagonalPatch 1 (cascadeScalarArray n (uniformCellAverage q n) σ))) :=
  rfl

private lemma stepReindex_patch (n : ℕ) (a : ℕ → ℝ) (e : Equiv.Perm ℕ) (σ : ℕ → LabeledLeaf n) :
    permuteJointArray e (compactScalarArray (diagonalPatch 1 (cascadeScalarArray n a σ))) =
      compactScalarArray (diagonalPatch 1 (cascadeScalarArray n a (fun i => σ (e i)))) := by
  funext ij
  rcases ij with ⟨i, j⟩
  simp only [permuteJointArray, compactScalarArray, diagonalPatch, cascadeScalarArray,
    e.injective.eq_iff]

private lemma stepReindex_invariant (n : ℕ) (b : ℕ → ℝ) (e : Equiv.Perm ℕ) :
    (cascadeReplicaLaw n b).map (fun σ i => σ (e i)) = cascadeReplicaLaw n b := by
  rw [cascadeReplicaLaw_eq_replicaLaw]
  exact replicaLaw_map_reindex _ (labeledLeafLaw n) (measurable_labeledLeafLaw n) e e.injective

private lemma stepReindex_core (n : ℕ) (a b : ℕ → ℝ) (e : Equiv.Perm ℕ) :
    ((cascadeReplicaLaw n b).map
        (fun σ => compactScalarArray (diagonalPatch 1 (cascadeScalarArray n a σ)))).map
      (permuteJointArray e) =
      (cascadeReplicaLaw n b).map
        (fun σ => compactScalarArray (diagonalPatch 1 (cascadeScalarArray n a σ))) := by
  have hT : Measurable
      (fun σ : ℕ → LabeledLeaf n => compactScalarArray (diagonalPatch 1 (cascadeScalarArray n a σ))) :=
    continuous_compactScalarArray.measurable.comp
      ((measurable_diagonalPatch 1).comp (measurable_cascadeScalarArray n a))
  have hr : Measurable (fun σ : ℕ → LabeledLeaf n => fun i => σ (e i)) := by fun_prop
  have hP : Measurable (permuteJointArray e) := (continuous_permuteJointArray e).measurable
  rw [Measure.map_map hP hT]
  have hc : permuteJointArray e ∘
      (fun σ => compactScalarArray (diagonalPatch 1 (cascadeScalarArray n a σ))) =
      (fun σ => compactScalarArray (diagonalPatch 1 (cascadeScalarArray n a σ))) ∘
        (fun σ : ℕ → LabeledLeaf n => fun i => σ (e i)) := by
    funext σ
    exact stepReindex_patch n a e σ
  rw [hc, ← Measure.map_map hT hr, stepReindex_invariant n b e]

public theorem StepReindex : Parisi.CascadeClassification.StepReindexStatement := by
  intro _ q _ n e
  rw [stepReindex_toMeasure]
  exact stepReindex_core n (uniformCellAverage q n) (uniformExponent n) e

end Parisi.CascadeClassification.Proofs
