module
public import Parisi.TorusSpectrum.Statements.Port

namespace Parisi.TorusSpectrum.Proofs

open Parisi Parisi.Spatial

private theorem norm_sq_ft_eq
    (hf : ∀ (d : Dim) (L : Side) (v : Vec d L) (k : Torus d L),
      ft v k = ZMod.piDFT (fun x => (v x : ℂ)) k / (Fintype.card (Torus d L) : ℂ))
    (d : Dim) (L : Side) (v : Vec d L) (k : Torus d L) :
    ‖ft v k‖ ^ 2 =
      ‖ZMod.piDFT (fun x => (v x : ℂ)) k‖ ^ 2 / (Fintype.card (Torus d L) : ℝ) ^ 2 := by
  rw [hf d L v k, norm_div, Complex.norm_natCast, div_pow]

private theorem sum_norm_piDFT_eq (d : Dim) (L : Side) (v : Vec d L) :
    ∑ k : Torus d L, ‖ZMod.piDFT (fun x => (v x : ℂ)) k‖ ^ 2 =
      (Fintype.card (Torus d L) : ℝ) * ∑ x, v x ^ 2 := by
  have key : ∑ k : Torus d L, ‖ZMod.piDFT (fun x => (v x : ℂ)) k‖ ^ 2 =
      (L.val : ℝ) ^ Fintype.card (Axis d) *
        ‖(WithLp.toLp 2 (fun x => (v x : ℂ)) : EuclideanSpace ℂ (Torus d L))‖ ^ 2 :=
    ZMod.sum_norm_piDFT_sq_eq
      (WithLp.toLp 2 (fun x => (v x : ℂ)) : EuclideanSpace ℂ (Torus d L))
  have hnorm : ‖(WithLp.toLp 2 (fun x => (v x : ℂ)) : EuclideanSpace ℂ (Torus d L))‖ ^ 2 =
      ∑ x, v x ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hcard : (Fintype.card (Torus d L) : ℝ) = (L.val : ℝ) ^ Fintype.card (Axis d) := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow]
  rw [key, hnorm, hcard]

public theorem TSParsevalAdapter : Parisi.TSParsevalAdapterStatement := by
  unfold Parisi.TSParsevalAdapterStatement Parisi.TSForwardStatement Parisi.TSParsevalStatement
  intro hf d L v
  have hpos : (0 : ℝ) < (Fintype.card (Torus d L) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : ∑ k : Torus d L, ‖ft v k‖ ^ 2 =
      ∑ k : Torus d L, ‖ZMod.piDFT (fun x => (v x : ℂ)) k‖ ^ 2 /
        (Fintype.card (Torus d L) : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun k _ => norm_sq_ft_eq hf d L v k
  rw [h1, ← Finset.sum_div, sum_norm_piDFT_eq d L v]
  unfold mean
  rw [div_eq_div_iff (pow_ne_zero 2 hpos.ne') hpos.ne']
  ring

end Parisi.TorusSpectrum.Proofs
