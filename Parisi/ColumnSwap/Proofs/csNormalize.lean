module
public import Parisi.ColumnSwap.Statements.Shorten

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

private theorem isOdd_const_mul {d : Dim} {L : Side} (r : Torus d L) (c : ℝ)
    (G : Field d L) (h : IsOdd r G) : IsOdd r (fun σ x => c * G σ x) := by
  intro σ x
  show c * G (flipped σ (x + x + r)) x = -(c * G σ x)
  rw [h σ x, mul_neg]

public theorem csNormalize : Parisi.csNormalizeStatement := by
  unfold Parisi.csNormalizeStatement
  intro hFormBound hScale d L r n R k a G hRep hOdd
  obtain ⟨U, hValid, hWidth, hMass, hVal⟩ := hRep
  subst hVal
  obtain ⟨hMass0, hBound, _⟩ := hFormBound n R U hValid
  rcases hMass0.eq_or_lt with h0 | hpos
  ·
    have hzero : ∀ σ z, U.value σ z = 0 := by
      intro σ z
      have hb := hBound σ z
      rw [← h0] at hb
      exact abs_nonpos_iff.mp hb
    refine ⟨0, U, ?_, ⟨hValid, by linarith⟩, hWidth, hOdd, ?_⟩
    · rw [abs_zero]
      linarith
    · intro σ z
      rw [hzero σ z, zero_mul]
  ·
    obtain ⟨V, hVValid, hVWidth, hVMass, hVVal⟩ :=
      hScale n R U (U.mass)⁻¹ hValid
    have hinv : |(U.mass)⁻¹| * U.mass = 1 := by
      rw [abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hfun : V.value = fun σ x => (U.mass)⁻¹ * U.value σ x :=
      funext fun σ => funext fun x => hVVal σ x
    refine ⟨U.mass, V, ?_, ⟨hVValid, le_of_eq (by rw [hVMass, hinv])⟩, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg hpos.le]
      exact hMass
    · rw [hVWidth]
      exact hWidth
    · rw [hfun]
      exact isOdd_const_mul r (U.mass)⁻¹ U.value hOdd
    · intro σ z
      rw [hVVal σ z, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

end Parisi.ColumnSwap.Proofs
