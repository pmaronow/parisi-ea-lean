module
public import Parisi.TorusSpectrum.Statements.Rank

namespace Parisi.TorusSpectrum.Proofs

private lemma dim_mul_lam_eq {d : Dim} {L : Side} (k : Parisi.Torus d L) :
    (d.val : ℝ) * Parisi.Spatial.lam k = ∑ i, (ZMod.stdAddChar (k i)).re := by
  have hd : (d.val : ℝ) ≠ 0 := by exact_mod_cast (PNat.pos d).ne'
  unfold Parisi.Spatial.lam Parisi.mean
  rw [Fintype.card_fin]
  field_simp

private lemma exp_dim_mul_lam_eq {d : Dim} {L : Side} (h : ℝ) (k : Parisi.Torus d L) :
    Real.exp (h * ((d.val : ℝ) * Parisi.Spatial.lam k)) =
      ∏ i : Parisi.Axis d, Real.exp (h * (ZMod.stdAddChar (k i)).re) := by
  rw [dim_mul_lam_eq k, Finset.mul_sum, Real.exp_sum]

public theorem TSFactor : Parisi.TSFactorStatement := by
  unfold Parisi.TSFactorStatement
  intro d L h
  calc ∑ k : Parisi.Torus d L, Real.exp (h * ((d.val : ℝ) * Parisi.Spatial.lam k))
      = ∑ k : Parisi.Torus d L, ∏ i : Parisi.Axis d, Real.exp (h * (ZMod.stdAddChar (k i)).re) :=
        Finset.sum_congr rfl fun k _ => exp_dim_mul_lam_eq h k
    _ = ∏ _i : Parisi.Axis d, ∑ a : ZMod L.val, Real.exp (h * (ZMod.stdAddChar a).re) :=
        (Fintype.prod_sum (κ := fun _ : Parisi.Axis d => ZMod L.val)
          (fun _ (a : ZMod L.val) => Real.exp (h * (ZMod.stdAddChar a).re))).symm
    _ = (∑ a : ZMod L.val, Real.exp (h * (ZMod.stdAddChar a).re)) ^ d.val := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Parisi.TorusSpectrum.Proofs
