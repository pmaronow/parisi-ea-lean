module
public import Parisi.Branch.Statements.Field

namespace Parisi.Branch.Proofs

open MeasureTheory ProbabilityTheory

private lemma bfm_mgf (γ s : ℝ) (hγ : 0 ≤ γ) :
    ∫ x, Real.exp (s * x) ∂(gaussianReal 0 γ.toNNReal) = Real.exp (γ * s ^ 2 / 2) := by
  have h : mgf id (gaussianReal 0 γ.toNNReal) s
      = Real.exp (0 * s + ((γ.toNNReal : NNReal) : ℝ) * s ^ 2 / 2) :=
    congrFun mgf_id_gaussianReal s
  rw [Real.coe_toNNReal γ hγ] at h
  have key : ∫ x, Real.exp (s * x) ∂(gaussianReal 0 γ.toNNReal)
      = mgf id (gaussianReal 0 γ.toNNReal) s := rfl
  rw [key, h]
  congr 1
  ring

private lemma bfm_sq (ε h : ℝ) :
    (ε * Real.exp (-2 * h)) ^ 2 = ε ^ 2 * Real.exp (-4 * h) := by
  have e : Real.exp (-4 * h) = Real.exp (-2 * h) * Real.exp (-2 * h) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  ring

private lemma bfm_fun (ε : ℝ) :
    (fun h : ℝ => (ε * Real.exp (-2 * h)) ^ 2) = fun h => ε ^ 2 * Real.exp (-4 * h) :=
  funext (bfm_sq ε)

public theorem BranchFieldMoments : Parisi.BranchFieldMomentsStatement := by
  unfold Parisi.BranchFieldMomentsStatement
  intro p ε
  unfold Parisi.Branch.fieldMoments
  have hγ : (0 : ℝ) ≤ p.γ := p.hγ.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Integrable (fun h : ℝ => ε * Real.exp (-2 * h)) (gaussianReal 0 p.γ.toNNReal)
    exact (integrable_exp_mul_gaussianReal (-2)).const_mul ε
  · show (∫ h : ℝ, ε * Real.exp (-2 * h) ∂(gaussianReal 0 p.γ.toNNReal))
        = ε * Real.exp (2 * p.γ)
    rw [integral_const_mul, bfm_mgf p.γ (-2) hγ,
      show p.γ * (-2) ^ 2 / 2 = 2 * p.γ by ring]
  · show Integrable (fun h : ℝ => (ε * Real.exp (-2 * h)) ^ 2) (gaussianReal 0 p.γ.toNNReal)
    rw [bfm_fun ε]
    exact (integrable_exp_mul_gaussianReal (-4)).const_mul (ε ^ 2)
  · show (∫ h : ℝ, (ε * Real.exp (-2 * h)) ^ 2 ∂(gaussianReal 0 p.γ.toNNReal))
        = ε ^ 2 * Real.exp (8 * p.γ)
    rw [bfm_fun ε, integral_const_mul, bfm_mgf p.γ (-4) hγ,
      show p.γ * (-4) ^ 2 / 2 = 8 * p.γ by ring]

end Parisi.Branch.Proofs
