module
public import Parisi.TorusSpectrum.Statements.Fourier

namespace Parisi.TorusSpectrum.Proofs

open Parisi Parisi.Spatial

private lemma stdAddChar_neg_re {N : ℕ} [NeZero N] (x : ZMod N) :
    (ZMod.stdAddChar (-x)).re = (ZMod.stdAddChar x).re := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.conj_re]

private lemma stdAddChar_signed_re {N : ℕ} [NeZero N] (c : Bool) (x : ZMod N) :
    (ZMod.stdAddChar (if c then -x else x)).re = (ZMod.stdAddChar x).re := by
  split_ifs with h
  · exact stdAddChar_neg_re x
  · rfl

private lemma signed_mul_signed {N : ℕ} (c : Bool) (a e : ZMod N) :
    (if c then -a else a) * (if c then -e else e) = a * e := by
  cases c <;> simp

private lemma lam_permuteAxes_eq {d : Dim} {L : Side} (π : Equiv.Perm (Axis d))
    (b : Axis d → Bool) (k : Torus d L) :
    lam (permuteAxes π b k) = lam k := by
  have hpt : ∀ i, (ZMod.stdAddChar (permuteAxes π b k i)).re =
      (ZMod.stdAddChar (k (π i))).re := by
    intro i
    simp only [permuteAxes]
    exact stdAddChar_signed_re (b i) (k (π i))
  have hsum : ∑ i, (ZMod.stdAddChar (permuteAxes π b k i)).re =
      ∑ i, (ZMod.stdAddChar (k i)).re := by
    simp only [hpt]
    exact Equiv.sum_comp π (fun j => (ZMod.stdAddChar (k j)).re)
  simp only [lam, mean]
  rw [hsum]

private lemma wave_permuteAxes_eq {d : Dim} {L : Side} (π : Equiv.Perm (Axis d))
    (b : Axis d → Bool) (k x : Torus d L) :
    wave (permuteAxes π b k) (permuteAxes π b x) = wave k x := by
  have hpt : ∀ i, permuteAxes π b x i * permuteAxes π b k i = x (π i) * k (π i) := by
    intro i
    simp only [permuteAxes]
    exact signed_mul_signed (b i) (x (π i)) (k (π i))
  unfold wave
  simp only [hpt]
  exact Equiv.prod_comp π (fun j => ZMod.stdAddChar (x j * k j))

public theorem TSAxes : Parisi.TSAxesStatement := by
  unfold Parisi.TSAxesStatement
  intro d L π b k
  exact ⟨lam_permuteAxes_eq π b k, fun x => wave_permuteAxes_eq π b k x⟩

end Parisi.TorusSpectrum.Proofs
