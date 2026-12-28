module
public import Parisi.TorusSpectrum.Statements.Port

namespace Parisi.TorusSpectrum.Proofs

private lemma stdAddChar_sum_eq_prod_finset {ι : Type} [DecidableEq ι] (N : ℕ) [NeZero N]
    (f : ι → ZMod N) (s : Finset ι) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro j s hj ih
    rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]

public theorem TSCharacter : Parisi.TSCharacterStatement := by
  intro d L k x
  simp only [Parisi.Spatial.wave, ZMod.piAddChar_apply, dotProduct]
  rw [stdAddChar_sum_eq_prod_finset]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]

end Parisi.TorusSpectrum.Proofs
