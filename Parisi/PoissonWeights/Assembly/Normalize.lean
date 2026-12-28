module
public import Parisi.PoissonWeights.Statements.Normalize
public import Parisi.PoissonWeights.Statements.Index

public section
open MeasureTheory OAI.IsingPerceptron
open scoped ENNReal
namespace Parisi.PoissonWeights
open Cascade

theorem measurable_jump (j : ℕ) : Measurable (fun e => jump e j) :=
  measurable_childLabelWeight (Nat.unpair j)

theorem massMeasurable : MassMeasurableStatement := by
  intro r m
  have h : ∀ α, Measurable fun ω => leafMass m ω α := by
    intro α
    exact Finset.measurable_fun_prod _ fun i _ => (measurable_jump (α i)).comp
      ((measurable_pi_apply (parentPath α i)).comp (measurable_pi_apply i))
  exact ⟨h, Measurable.tsum h⟩

theorem normalize_of_atoms (ha : WeightAtomStatement) (hc : CountableLawStatement)
    (hm : AtomMeasurableStatement) (hp : MassMeasurableStatement) : NormalizeStatement := by
  intro r m
  constructor
  · apply hc _ _ (weights m)
    intro α
    simp only [ha r m]
    exact hm r m α ((hp r m).1 α) (hp r m).2
  · intro ω h₀ htop α
    rw [ha r m ω α, ite_eq_left ⟨h₀.ne', htop.ne⟩]

end Parisi.PoissonWeights
