module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory
open Parisi Parisi.ST

variable {d : Dim} {L : Side}

private lemma st_ro_integrate_fixed (D V U : RoPair d L → ℝ)
    (hD : Integrable D (roLaw d L)) (hV : Integrable V (roLaw d L)) (hU : Integrable U (roLaw d L))
    (q : ℝ) :
    ∫ x, (V x * (q * q) + (2 * D x) * q + U x) ∂roLaw d L =
      (∫ x, V x ∂roLaw d L) * (q * q) + (2 * ∫ x, D x ∂roLaw d L) * q + ∫ x, U x ∂roLaw d L := by
  have hVq : Integrable (fun x => V x * (q * q)) (roLaw d L) := hV.mul_const (q * q)
  have hDq : Integrable (fun x => 2 * D x * q) (roLaw d L) := (hD.const_mul 2).mul_const q
  have hVD : Integrable (fun x => V x * (q * q) + 2 * D x * q) (roLaw d L) := hVq.add hDq
  rw [integral_add hVD hU, integral_add hVq hDq, integral_mul_const, integral_mul_const,
    integral_const_mul]

public theorem StRoIntegrate : Parisi.StRoIntegrateStatement := by
  intro d L D V U hD hV hU hpos q
  have hnn : 0 ≤ ∫ x, (V x * (q * q) + (2 * D x) * q + U x) ∂roLaw d L :=
    integral_nonneg fun x => hpos x q
  rw [st_ro_integrate_fixed D V U hD hV hU q] at hnn
  exact hnn

end Parisi.SingleTransfer.Proofs
