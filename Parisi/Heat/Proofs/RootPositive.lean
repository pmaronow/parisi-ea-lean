module
public import Parisi.Heat.Statements.Scalar

namespace Parisi.Heat.Proofs

public theorem RootPositive : Parisi.Heat.RootPositiveStatement := by
  intro g hF _hA u hu
  unfold Parisi.Heat.varDeriv
  have hs : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hc : HasDerivAt (fun a => Parisi.Heat.amp g (Real.sqrt a))
      (Real.sqrt u * Parisi.Heat.amp (deriv (deriv g)) (Real.sqrt u) * (1 / (2 * Real.sqrt u)))
      u :=
    (hF (Real.sqrt u)).comp u (Real.hasDerivAt_sqrt hu.ne')
  have hval : Real.sqrt u * Parisi.Heat.amp (deriv (deriv g)) (Real.sqrt u) *
      (1 / (2 * Real.sqrt u)) = Parisi.Heat.amp (deriv (deriv g)) (Real.sqrt u) / 2 := by
    field_simp
  exact (hc.congr_deriv hval).hasDerivWithinAt

end Parisi.Heat.Proofs
