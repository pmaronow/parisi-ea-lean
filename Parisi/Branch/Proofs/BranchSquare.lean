module
public import Parisi.Branch.Statements.Shift

namespace Parisi.Branch.Proofs

open ProbabilityTheory

private lemma coe_gamma_toNNReal (p : Parameters) :
    ((p.γ.toNNReal : NNReal) : ℝ) = p.γ := by
  rw [Real.toNNReal_of_nonneg p.hγ.le]
  rfl

private lemma square_pointwise (p : Parameters) (a h : ℝ) :
    gaussianPDFReal 0 p.γ.toNNReal h * Parisi.Branch.rn p a h =
      gaussianPDFReal a p.γ.toNNReal h := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [Parisi.Branch.rn, coe_gamma_toNNReal]
  rw [mul_assoc ((Real.sqrt (2 * Real.pi * p.γ))⁻¹), ← Real.exp_add]
  congr 2
  ring

public theorem BranchSquare : Parisi.BranchSquareStatement := by
  unfold Parisi.BranchSquareStatement
  intro p a h
  exact square_pointwise p a h

end Parisi.Branch.Proofs
