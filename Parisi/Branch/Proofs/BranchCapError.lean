module
public import Parisi.Branch.Statements.Shift

namespace Parisi.Branch.Proofs

open MeasureTheory
open Parisi.Branch

private theorem capError_pointwise (p : Parisi.Parameters) (a R B : ℝ) (f : ℝ → ℂ)
    (hB : 0 ≤ B) (hf : ∀ h, ‖f h‖ ≤ B)
    (hcap : ∀ h, |rn p a h - cap p a R h| ≤ (rn p a h)^2 / R) (h : ℝ) :
    ‖(rn p a h : ℂ) * f h - (cap p a R h : ℂ) * f h‖ ≤ B / R * (rn p a h)^2 := by
  have hdiff : (rn p a h : ℂ) * f h - (cap p a R h : ℂ) * f h
      = ((rn p a h - cap p a R h : ℝ) : ℂ) * f h := by
    push_cast
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |rn p a h - cap p a R h| * ‖f h‖ ≤ |rn p a h - cap p a R h| * B :=
    mul_le_mul_of_nonneg_left (hf h) (abs_nonneg _)
  have h2 : |rn p a h - cap p a R h| * B ≤ (rn p a h)^2 / R * B :=
    mul_le_mul_of_nonneg_right (hcap h) hB
  calc |rn p a h - cap p a R h| * ‖f h‖ ≤ (rn p a h)^2 / R * B := h1.trans h2
    _ = B / R * (rn p a h)^2 := by ring

private theorem capError_majorant_integral (p : Parisi.Parameters) (a R B : ℝ)
    (hsqInt_eq : (∫ h, (rn p a h)^2 ∂gauss p) = Real.exp (a^2 / p.γ)) :
    (∫ h, B / R * (rn p a h)^2 ∂gauss p) = cost p a B / R := by
  rw [integral_const_mul, hsqInt_eq]
  unfold cost
  ring

public theorem BranchCapError : Parisi.BranchCapErrorStatement := by
  unfold Parisi.BranchCapErrorStatement
  intro p a R f B _hR hf hcm hcapInt hcap hsqInt hsqInt_eq
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hf 0)
  have hrf : Integrable (fun h => (rn p a h : ℂ) * f h) (gauss p) := hcm.1
  have hcf : Integrable (fun h => (cap p a R h : ℂ) * f h) (gauss p) := hcapInt

  rw [← hcm.2]

  have key : (∫ h, (rn p a h : ℂ) * f h ∂gauss p) - (∫ h, (cap p a R h : ℂ) * f h ∂gauss p)
      = ∫ h, ((rn p a h : ℂ) * f h - (cap p a R h : ℂ) * f h) ∂gauss p :=
    (integral_sub hrf hcf).symm
  rw [key]

  have hbound : ‖∫ h, ((rn p a h : ℂ) * f h - (cap p a R h : ℂ) * f h) ∂gauss p‖
      ≤ ∫ h, B / R * (rn p a h)^2 ∂gauss p :=
    norm_integral_le_of_norm_le (hsqInt.const_mul (B / R))
      (ae_of_all _ fun h => capError_pointwise p a R B f hB hf hcap h)
  exact hbound.trans_eq (capError_majorant_integral p a R B hsqInt_eq)

end Parisi.Branch.Proofs
