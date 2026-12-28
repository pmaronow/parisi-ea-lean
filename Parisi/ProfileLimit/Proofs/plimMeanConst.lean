module
public import Parisi.ProfileLimit.Statements.Translation

namespace Parisi.ProfileLimit.Proofs

private lemma card_cast_ne_zero (V : Type) [Fintype V] [Nonempty V] :
    (Fintype.card V : ℝ) ≠ 0 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  exact Nat.cast_ne_zero.mpr hpos.ne'

private lemma mean_const_eq (V : Type) [Fintype V] [Nonempty V] (f : V → ℝ) (b : ℝ)
    (hf : ∀ i, f i = b) : Parisi.mean f = b := by
  have hfun : f = fun _ => b := funext hf
  subst hfun
  unfold Parisi.mean
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [div_eq_iff (card_cast_ne_zero V)]
  ring

public theorem plimMeanConst : Parisi.plimMeanConstStatement := by
  intro V _ _ f b hf
  exact mean_const_eq V f b hf

end Parisi.ProfileLimit.Proofs
