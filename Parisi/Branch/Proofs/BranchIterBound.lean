module
public import Parisi.Branch.Statements.Field

namespace Parisi.Branch.Proofs

open MeasureTheory

private lemma iterBound_inner {n : ℕ} (x : Parisi.Branch.Site n) (r : x.A → x.G → ℂ) (K : ℝ)
    (hmom : x.moments) (hK : 0 ≤ K) (hbound : ∀ a g, ‖r a g‖ ≤ K * x.major a g)
    (a : x.A) : ‖∫ g, r a g ∂x.μG‖ ≤ K * x.d.W := by
  have hB : ∀ a, Integrable (x.major a) x.μG ∧ (∫ g, x.major a g ∂x.μG) ≤ x.d.W :=
    And.right hmom
  have hmaj : Integrable (x.major a) x.μG := (hB a).1
  have hle : (∫ g, x.major a g ∂x.μG) ≤ x.d.W := (hB a).2
  have hint : Integrable (fun g => K * x.major a g) x.μG := hmaj.const_mul K
  have h1 : ‖∫ g, r a g ∂x.μG‖ ≤ ∫ g, K * x.major a g ∂x.μG :=
    norm_integral_le_of_norm_le hint (ae_of_all _ fun g => hbound a g)
  rw [integral_const_mul] at h1
  have h2 : K * (∫ g, x.major a g ∂x.μG) ≤ K * x.d.W :=
    mul_le_mul_of_nonneg_left hle hK
  exact h1.trans h2

public theorem BranchIterBound : Parisi.BranchIterBoundStatement := by
  unfold Parisi.BranchIterBoundStatement
  intro n x r K hmom _hsec hK hbound
  have hA : IsProbabilityMeasure x.μA := inferInstance
  have hin : ∀ a, ‖∫ g, r a g ∂x.μG‖ ≤ K * x.d.W :=
    fun a => iterBound_inner x r K hmom hK hbound a
  have hout := norm_integral_le_of_norm_le_const (μ := x.μA) (ae_of_all _ hin)
  have hone : x.μA.real Set.univ = 1 := by simp
  rw [hone, mul_one] at hout
  show ‖∫ a, ∫ g, r a g ∂x.μG ∂x.μA‖ ≤ K * x.d.W
  exact hout

end Parisi.Branch.Proofs
