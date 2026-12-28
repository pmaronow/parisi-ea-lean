module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

open Parisi.Local Parisi.PinRemoval

section Smooth

variable {U I : Type} [Fintype U] [Fintype I]

private theorem contDiff_lin_apply (a : I → ℝ) :
    ContDiff ℝ 2 (fun x : I → ℝ => lin a x) := by
  show ContDiff ℝ 2 (fun x : I → ℝ => ∑ i, a i * x i)
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)

omit [Fintype U] in
private theorem contDiff_rawMass (q : U → ℝ) (D : U → I → ℝ) (u : U) :
    ContDiff ℝ 2 (fun x : I → ℝ => rawMass q D x u) := by
  show ContDiff ℝ 2 (fun x : I → ℝ => q u * Real.exp (lin (D u) x))
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_lin_apply (D u)))

private theorem contDiff_mass_sum (q : U → ℝ) (D : U → I → ℝ) :
    ContDiff ℝ 2 (fun x : I → ℝ => ∑ u, rawMass q D x u) :=
  ContDiff.sum fun u _ => contDiff_rawMass q D u

private theorem contDiff_lawAt (q : U → ℝ) (D : U → I → ℝ)
    (hpos : ∀ x : I → ℝ, 0 < ∑ u, rawMass q D x u) (u : U) :
    ContDiff ℝ 2 (fun x : I → ℝ => lawAt q D x u) := by
  show ContDiff ℝ 2 (fun x : I → ℝ => rawMass q D x u / ∑ v, rawMass q D x v)
  have hne : ∀ x : I → ℝ, (∑ v, rawMass q D x v) ≠ 0 := fun x => (hpos x).ne'
  exact (contDiff_rawMass q D u).div (contDiff_mass_sum q D) hne

private theorem contDiff_joint (q : U → ℝ) (D : U → I → ℝ)
    (hpos : ∀ x : I → ℝ, 0 < ∑ u, rawMass q D x u) (n : ℕ) (t : Fin n → U) :
    ContDiff ℝ 2 (fun x : I → ℝ => joint (lawAt q D x) t) := by
  show ContDiff ℝ 2 (fun x : I → ℝ => ∏ a, lawAt q D x (t a))
  exact contDiff_prod fun a _ => contDiff_lawAt q D hpos (t a)

private theorem contDiff_response (q : U → ℝ) (D : U → I → ℝ)
    (hpos : ∀ x : I → ℝ, 0 < ∑ u, rawMass q D x u) (n : ℕ) (f : (Fin n → U) → ℝ) :
    ContDiff ℝ 2 (response q D f) := by
  show ContDiff ℝ 2 (fun x : I → ℝ => ∑ t, joint (lawAt q D x) t * f t)
  exact ContDiff.sum fun t _ => (contDiff_joint q D hpos n t).mul contDiff_const

end Smooth

public theorem pinRemovalSmooth : Parisi.pinRemovalSmoothStatement := by
  unfold Parisi.pinRemovalSmoothStatement
  intro U I _ _ q D hpos n f
  exact contDiff_response q D hpos n f

end Parisi.PinRemoval.Proofs
