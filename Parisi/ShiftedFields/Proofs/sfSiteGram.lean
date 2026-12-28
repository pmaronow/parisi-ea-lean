module
public import Parisi.ShiftedFields.Statements.Pair

namespace Parisi.ShiftedFields.Proofs

public theorem sfSiteGram : Parisi.sfSiteGramStatement := by
  intro γ u hγ hu b c
  dsimp only
  have hs : 0 < γ + u := by linarith
  have hsne : γ + u ≠ 0 := hs.ne'
  have hsq : Real.sqrt (γ + u) * Real.sqrt (γ + u) = γ + u := Real.mul_self_sqrt hs.le
  have hsg : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
  have hsu : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu
  have hnn : 0 ≤ γ * u / (γ + u) := div_nonneg (mul_nonneg hγ.le hu) hs.le
  have hsr : Real.sqrt (γ * u / (γ + u)) * Real.sqrt (γ * u / (γ + u)) = γ * u / (γ + u) :=
    Real.mul_self_sqrt hnn
  have hw : u / (γ + u) * (γ + u) = u := div_mul_cancel₀ u hsne
  cases b <;> cases c <;>
    simp only [Parisi.sfCoeffs, Bool.false_eq_true, ↓reduceIte]
  ·
    linear_combination hsg + hsu - hsq
  ·
    linear_combination hsu - (u / (γ + u)) * hsq - hw
  ·
    linear_combination hsu - (u / (γ + u)) * hsq - hw
  ·
    linear_combination hsu - (u / (γ + u)) * (u / (γ + u)) * hsq - hsr
      - (1 + u / (γ + u)) * hw

end Parisi.ShiftedFields.Proofs
