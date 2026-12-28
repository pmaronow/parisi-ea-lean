module
public import Parisi.Branch.Statements.Shift

namespace Parisi.Branch.Proofs

open MeasureTheory ProbabilityTheory

private lemma rn_eq_exp (p : Parisi.Parameters) (a h : ℝ) :
    Parisi.Branch.rn p a h =
      Real.exp (-(a ^ 2 / (2 * p.γ))) * Real.exp ((a / p.γ) * h) := by
  unfold Parisi.Branch.rn
  rw [← Real.exp_add]
  congr 1
  ring

private lemma rn_sq_eq_exp (p : Parisi.Parameters) (a h : ℝ) :
    Parisi.Branch.rn p a h ^ 2 =
      Real.exp (-(a ^ 2 / p.γ)) * Real.exp ((2 * a / p.γ) * h) := by
  unfold Parisi.Branch.rn
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma gauss_integrable_exp (p : Parisi.Parameters) (c : ℝ) :
    Integrable (fun h => Real.exp (c * h)) (Parisi.Branch.gauss p) :=
  integrable_exp_mul_gaussianReal c

private lemma gauss_integral_exp (p : Parisi.Parameters) (c : ℝ) :
    ∫ h, Real.exp (c * h) ∂(Parisi.Branch.gauss p) = Real.exp (c ^ 2 * p.γ / 2) := by
  have hm : ∫ h, Real.exp (c * h) ∂(gaussianReal 0 p.γ.toNNReal) =
      Real.exp (0 * c + ((p.γ.toNNReal : NNReal) : ℝ) * c ^ 2 / 2) :=
    congrFun (mgf_id_gaussianReal (μ := 0) (v := p.γ.toNNReal)) c
  have hv : ((p.γ.toNNReal : NNReal) : ℝ) = p.γ := Real.coe_toNNReal _ p.hγ.le
  show ∫ h, Real.exp (c * h) ∂(gaussianReal 0 p.γ.toNNReal) = _
  rw [hm, hv]
  congr 1
  ring

private lemma branch_likelihood (p : Parisi.Parameters) (a : ℝ) :
    Integrable (Parisi.Branch.rn p a) (Parisi.Branch.gauss p) ∧
    Integrable (fun h => (Parisi.Branch.rn p a h) ^ 2) (Parisi.Branch.gauss p) ∧
    (∫ h, (Parisi.Branch.rn p a h) ^ 2 ∂(Parisi.Branch.gauss p)) = Real.exp (a ^ 2 / p.γ) := by
  have hγ : p.γ ≠ 0 := p.hγ.ne'
  have hfun : Parisi.Branch.rn p a =
      fun h => Real.exp (-(a ^ 2 / (2 * p.γ))) * Real.exp ((a / p.γ) * h) :=
    funext (rn_eq_exp p a)
  have hsq : (fun h => (Parisi.Branch.rn p a h) ^ 2) =
      fun h => Real.exp (-(a ^ 2 / p.γ)) * Real.exp ((2 * a / p.γ) * h) :=
    funext (rn_sq_eq_exp p a)
  have hI1 : Integrable (Parisi.Branch.rn p a) (Parisi.Branch.gauss p) := by
    rw [hfun]
    exact (gauss_integrable_exp p (a / p.γ)).const_mul _
  have hI2 : Integrable (fun h => (Parisi.Branch.rn p a h) ^ 2) (Parisi.Branch.gauss p) := by
    rw [hsq]
    exact (gauss_integrable_exp p (2 * a / p.γ)).const_mul _
  refine ⟨hI1, hI2, ?_⟩
  rw [hsq, integral_const_mul, gauss_integral_exp, ← Real.exp_add]
  congr 1
  field_simp
  ring

public theorem BranchLikelihood : Parisi.BranchLikelihoodStatement := by
  unfold Parisi.BranchLikelihoodStatement
  intro p a
  exact branch_likelihood p a

end Parisi.Branch.Proofs
