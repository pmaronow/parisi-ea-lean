module
public import Parisi.AuxLevel.Statements.Isolation

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private theorem sign_mul_sign_self (s : Bool) : Parisi.sign s * Parisi.sign s = 1 := by
  cases s <;> simp [Parisi.sign]

private theorem signedVec_sign_self {d : Dim} {L : Side} (σ : Spin (Torus d L)) :
    signedVec σ (fun x => Parisi.sign (σ x)) = fun _ => (1 : ℝ) := by
  funext x
  exact sign_mul_sign_self (σ x)

private theorem centered_row_sum {d : Dim} {L : Side} (hS : SpectrumFacts d L) (x : Torus d L) :
    ∑ y, centered d L x y = 0 :=
  (hS.2.2.2.2.2.2.1 x).2

private theorem act_centered_one {d : Dim} {L : Side} (hS : SpectrumFacts d L) :
    act (centered d L) (fun _ => (1 : ℝ)) = 0 := by
  funext x
  show ∑ y, centered d L x y * (1 : ℝ) = 0
  simp only [mul_one]
  exact centered_row_sum hS x

private theorem ip_zero_right {d : Dim} {L : Side} (v : Vec d L) :
    ip v 0 = 0 := by
  unfold ip
  simp

public theorem ALTerminal : Parisi.ALTerminalStatement := by
  unfold Parisi.ALTerminalStatement Parisi.alTerminal
  intro p d L hS hC j σ z
  have h : (∑ x, Parisi.alF p j σ x z * Parisi.sign (σ x)) =
      Parisi.Spatial.ip (psiLevel p j z σ)
        (act (centered d L) (signedVec σ (fun x => Parisi.sign (σ x)))) :=
    hC j σ z (fun x => Parisi.sign (σ x))
  rw [signedVec_sign_self σ, act_centered_one hS, ip_zero_right] at h
  exact h

end Parisi.AuxLevel.Proofs
