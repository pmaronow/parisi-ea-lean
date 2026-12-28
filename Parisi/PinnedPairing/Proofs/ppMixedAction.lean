module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs

open Parisi Parisi.Spatial

private theorem mixed_matrix_apply {d : Dim} {L : Side} (B : Finset (Torus d L)) (k : ℕ)
    (σ : Config d L) (x y : Torus d L) :
    matrix (ppMixedWord B k) σ false x y =
      (ppMask B 2 k).value σ x * convolve (0 : Torus d L) false x y := by
  simp [matrix, ppMixedWord, factorValue, mul, identity, diag, mul_ite, ite_mul]

private theorem mixed_applyChain_apply {d : Dim} {L : Side} (B : Finset (Torus d L)) (k : ℕ)
    (hlow : ∀ τ : Config d L,
      gradLo d L τ = act (convolve (0 : Torus d L)) (phiDiff (unit d L) 0 1 τ))
    (σ : Config d L) (x : Torus d L) :
    applyChain (ppMixedWord B k) (ppHalf d L) σ x =
      (ppMask B 2 k).value σ x * (gradLo d L σ x / 2) := by
  have hlx : gradLo d L σ x =
      ∑ y, convolve (0 : Torus d L) false x y * phiDiff (unit d L) 0 1 σ y :=
    congrFun (hlow σ) x
  have h1 : applyChain (ppMixedWord B k) (ppHalf d L) σ x =
      ∑ y, (ppMask B 2 k).value σ x * convolve (0 : Torus d L) false x y *
        (phiDiff (unit d L) 0 1 σ y / 2) := by
    simp only [applyChain, act, mixed_matrix_apply, ppHalf]
  rw [h1]
  calc ∑ y, (ppMask B 2 k).value σ x * convolve (0 : Torus d L) false x y *
          (phiDiff (unit d L) 0 1 σ y / 2)
      = (ppMask B 2 k).value σ x *
          ((∑ y, convolve (0 : Torus d L) false x y * phiDiff (unit d L) 0 1 σ y) / 2) := by
        rw [Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = (ppMask B 2 k).value σ x * (gradLo d L σ x / 2) := by rw [hlx]

public theorem ppMixedAction : Parisi.ppMixedActionStatement := by
  intro d L B k hmask hlow hgL hgH σ x
  have hAx : (ppAxis d L).field σ x = gradHi d L σ x := by
    simp [Shift.field, ppAxis, gradHi]
  have hL : gradLo d L (move σ x) 0 = gradLo d L σ x := by
    simpa using hgL.2 σ x 0
  have hH : gradHi d L (move σ x) 0 = gradHi d L σ x := by
    simpa using hgH.2 σ x 0
  have hA := mixed_applyChain_apply B k hlow σ x
  have hm := hmask σ x
  simp only [ppCross]
  rw [hL, hH, hAx, hA, hm]
  ring

end Parisi.PinnedPairing.Proofs
