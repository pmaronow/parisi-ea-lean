module
public import Parisi.AtomicApproximation.Statements.Rounding

namespace Parisi.AtomicApproximation.Proofs

open MeasureTheory

private theorem trialNodes_finite (n : ℕ) :
    ({y : ℝ | y ∈ SpinGlass.scalarTrialNodes n}).Finite :=
  (SpinGlass.scalarTrialNodes n).toFinset.finite_toSet.subset
    (fun _ hy => List.mem_toFinset.mpr hy)

private theorem trialNodes_isClosed (n : ℕ) :
    IsClosed {y : ℝ | y ∈ SpinGlass.scalarTrialNodes n} :=
  (trialNodes_finite n).isClosed

private theorem trialPreimage_isClosed (n : ℕ) :
    IsClosed {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ SpinGlass.scalarTrialNodes n} :=
  (trialNodes_isClosed n).preimage continuous_subtype_val

public theorem TrialGrid : Parisi.AtomicApproximation.TrialGridStatement := by
  unfold Parisi.AtomicApproximation.TrialGridStatement
  intro ν n
  obtain ⟨h₁, h₂, h₃, h₄⟩ := SpinGlass.scalarTrialApproximation_isTrialGrid ν n
  refine ⟨h₁, h₂, h₃, ?_⟩
  intro x hx
  have hae : {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ SpinGlass.scalarTrialNodes n} ∈
      ae (SpinGlass.scalarTrialApproximation ν n).toMeasure := h₄
  exact Measure.support_subset_of_isClosed (trialPreimage_isClosed n) hae hx

end Parisi.AtomicApproximation.Proofs
