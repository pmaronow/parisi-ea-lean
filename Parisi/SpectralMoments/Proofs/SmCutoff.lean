module
public import Parisi.SpectralMoments.Statements.Angular

namespace Parisi.SpectralMoments.Proofs

open Parisi Parisi.Spatial

private lemma re_stdAddChar_neg {N : ℕ} [NeZero N] (x : ZMod N) :
    (ZMod.stdAddChar (-x)).re = (ZMod.stdAddChar x).re := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.conj_re]

private lemma re_stdAddChar_signed {N : ℕ} [NeZero N] (c : Bool) (x : ZMod N) :
    (ZMod.stdAddChar (if c then -x else x)).re = (ZMod.stdAddChar x).re := by
  split_ifs with h
  · exact re_stdAddChar_neg x
  · rfl

private lemma permuteAxes_re_sum {d : Dim} {L : Side} (π : Equiv.Perm (Axis d))
    (b : Axis d → Bool) (k : Torus d L) :
    ∑ i, (ZMod.stdAddChar (permuteAxes π b k i)).re = ∑ i, (ZMod.stdAddChar (k i)).re := by
  have hpt : ∀ i, (ZMod.stdAddChar (permuteAxes π b k i)).re =
      (ZMod.stdAddChar (k (π i))).re := by
    intro i
    exact re_stdAddChar_signed (b i) (k (π i))
  simp only [hpt]
  exact Equiv.sum_comp π (fun j => (ZMod.stdAddChar (k j)).re)

private lemma lam_permuteAxes {d : Dim} {L : Side} (π : Equiv.Perm (Axis d))
    (b : Axis d → Bool) (k : Torus d L) :
    lam (permuteAxes π b k) = lam k := by
  simp only [lam, mean, permuteAxes_re_sum π b k]

public theorem SmCutoff : Parisi.SmCutoffStatement := by
  unfold Parisi.SmCutoffStatement Parisi.SmInvariant
  intro d L π b k
  exact lam_permuteAxes π b k

end Parisi.SpectralMoments.Proofs
