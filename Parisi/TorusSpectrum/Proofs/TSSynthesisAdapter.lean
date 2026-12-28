module
public import Parisi.TorusSpectrum.Statements.Port

namespace Parisi.TorusSpectrum.Proofs

open Parisi.Spatial

private theorem card_cast_ne_zero (d : Dim) (L : Side) :
    (Fintype.card (Torus d L) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

private theorem piIDFT_scaled_eq (d : Dim) (L : Side) (v : Vec d L) (g : Torus d L → ℂ)
    (hinv : Parisi.TSInverseSumStatement)
    (hs : ∀ x, (v x : ℂ) = ∑ k, g k * wave k x) :
    ZMod.piIDFT (fun k => g k * (Fintype.card (Torus d L) : ℂ)) = fun x => (v x : ℂ) := by
  funext x
  rw [hinv d L (fun k => g k * (Fintype.card (Torus d L) : ℂ)) x, hs x]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_div_cancel_right₀ (g k) (card_cast_ne_zero d L)]

private theorem piDFT_cast_eq (d : Dim) (L : Side) (v : Vec d L) (g : Torus d L → ℂ)
    (hinv : Parisi.TSInverseSumStatement)
    (hs : ∀ x, (v x : ℂ) = ∑ k, g k * wave k x) :
    ZMod.piDFT (fun x => (v x : ℂ)) = fun k => g k * (Fintype.card (Torus d L) : ℂ) := by
  rw [← piIDFT_scaled_eq d L v g hinv hs, ZMod.piDFT_piIDFT]

public theorem TSSynthesisAdapter : Parisi.TSSynthesisAdapterStatement := by
  intro hfwd hinv d L v g hs
  funext k
  rw [hfwd d L v k, congrFun (piDFT_cast_eq d L v g hinv hs) k]
  exact mul_div_cancel_right₀ (g k) (card_cast_ne_zero d L)

end Parisi.TorusSpectrum.Proofs
