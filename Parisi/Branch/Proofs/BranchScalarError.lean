module
public import Parisi.Branch.Statements.Field

namespace Parisi.Branch.Proofs

open MeasureTheory ProbabilityTheory Parisi Parisi.Branch

private instance gauss_isProb (p : Parameters) : IsProbabilityMeasure (gauss p) := by
  unfold gauss
  infer_instance

private theorem scalarError_core (p : Parameters) (ε : ℝ) (f : ℝ → ℂ) (A D : ℂ) (K : ℝ)
    (hm : fieldMoments p ε) (hf : Integrable f (gauss p))
    (hb : ∀ h, ‖f h - A - (arg ε h : ℂ) * D‖ ≤ K * arg ε h ^ 2) :
    ‖(∫ h, f h ∂gauss p) - A - (linFactor p ε : ℂ) * D‖ ≤ K * quadFactor p ε := by
  unfold fieldMoments at hm
  obtain ⟨hint, hmean, hint2, hmean2⟩ := hm
  have hI : Integrable (fun h => (arg ε h : ℂ) * D) (gauss p) :=
    hint.ofReal.mul_const D
  have hA : Integrable (fun _ : ℝ => A) (gauss p) := integrable_const A
  have hlin : ∫ h, (arg ε h : ℂ) * D ∂gauss p = (linFactor p ε : ℂ) * D := by
    rw [integral_mul_const, integral_complex_ofReal, hmean]
  have h1 : ∫ h, (f h - A - (arg ε h : ℂ) * D) ∂gauss p
      = (∫ h, (f h - A) ∂gauss p) - ∫ h, (arg ε h : ℂ) * D ∂gauss p :=
    integral_sub (hf.sub hA) hI
  have h2 : ∫ h, (f h - A) ∂gauss p = (∫ h, f h ∂gauss p) - ∫ h, A ∂gauss p :=
    integral_sub hf hA
  have hr_eq : ∫ h, (f h - A - (arg ε h : ℂ) * D) ∂gauss p
      = (∫ h, f h ∂gauss p) - A - (linFactor p ε : ℂ) * D := by
    rw [h1, h2, hlin, integral_const]
    simp
  have hK : Integrable (fun h => K * arg ε h ^ 2) (gauss p) := hint2.const_mul K
  calc ‖(∫ h, f h ∂gauss p) - A - (linFactor p ε : ℂ) * D‖
      = ‖∫ h, (f h - A - (arg ε h : ℂ) * D) ∂gauss p‖ := by rw [hr_eq]
    _ ≤ ∫ h, K * arg ε h ^ 2 ∂gauss p :=
        norm_integral_le_of_norm_le hK (Filter.Eventually.of_forall hb)
    _ = K * quadFactor p ε := by rw [integral_const_mul, hmean2]

public theorem BranchScalarError : Parisi.BranchScalarErrorStatement := by
  unfold Parisi.BranchScalarErrorStatement
  intro p ε f A D K hm hf hb
  exact scalarError_core p ε f A D K hm hf hb

end Parisi.Branch.Proofs
