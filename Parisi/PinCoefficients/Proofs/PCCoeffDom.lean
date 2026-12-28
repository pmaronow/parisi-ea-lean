module
public import Parisi.PinCoefficients.Statements.Integration

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory
open Parisi Parisi.Spatial Parisi.PC

private theorem wc_norm_le_major (p : Parameters) (d : Dim) (L : Side)
    (B : Finset (Torus d L)) (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ)
    (i : System) (β : B → ℕ) (k : ℕ) (hpos : ∀ z, 0 < likelihood p B z)
    (hcoeff : ∀ e, |coeff p i B F β e| ≤ count B.card k * capN p i B (k+1) e)
    (e : Env d L) :
    ‖wc p i B F W β e‖ ≤ count B.card k * major p i B W (k+1) e := by
  have hL : 0 < likelihood p B e.1 := hpos e.1
  have hW : 0 ≤ likelihood p B e.1 * |W e.1| := by positivity
  have hc := hcoeff e
  rw [Real.norm_eq_abs]
  unfold PC.wc PC.major
  rw [abs_mul, abs_mul, abs_of_pos hL]
  calc likelihood p B e.1 * |W e.1| * |coeff p i B F β e|
      ≤ likelihood p B e.1 * |W e.1| * (count B.card k * capN p i B (k+1) e) :=
        mul_le_mul_of_nonneg_left hc hW
    _ = count B.card k * (likelihood p B e.1 * |W e.1| * capN p i B (k+1) e) := by ring

public theorem PCCoeffDom : Parisi.PCCoeffDomStatement := by
  intro p d L B F W i β k hpos hmeas hmaj hcoeff
  have hint : Integrable (fun e => count B.card k * major p i B W (k+1) e) (ambient d L) :=
    hmaj.const_mul _
  exact hint.mono' hmeas.aestronglyMeasurable
    (ae_of_all _ (wc_norm_le_major p d L B F W i β k hpos hcoeff))

end Parisi.PinCoefficients.Proofs
