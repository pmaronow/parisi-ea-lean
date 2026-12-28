module
public import Parisi.SpectralMoments.Statements.Angular

namespace Parisi.SpectralMoments.Proofs

private lemma stdAddChar_pow_natCast (N : ℕ) [NeZero N] (k : ZMod N) (n : ℕ) :
    ZMod.stdAddChar k ^ n = ZMod.stdAddChar ((n : ZMod N) * k) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

private lemma re_stdAddChar_neg (N : ℕ) [NeZero N] (a : ZMod N) :
    (ZMod.stdAddChar (-a)).re = (ZMod.stdAddChar a).re := by
  rw [AddChar.map_neg_eq_conj, Complex.conj_re]

public theorem SmShort : Parisi.SmShortStatement := by
  intro L x k
  have : NeZero L.val := ⟨by have := L.2; omega⟩
  rw [stdAddChar_pow_natCast]
  rcases le_total x.val (-x).val with h | h
  · rw [min_eq_left h, ZMod.natCast_zmod_val]
  · rw [min_eq_right h, ZMod.natCast_zmod_val, neg_mul, re_stdAddChar_neg]

end Parisi.SpectralMoments.Proofs
