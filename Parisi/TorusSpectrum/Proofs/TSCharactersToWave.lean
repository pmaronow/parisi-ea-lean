module
public import Parisi.TorusSpectrum.Statements.Port

namespace Parisi.TorusSpectrum.Proofs

public theorem TSCharactersToWave : Parisi.TSCharactersToWaveStatement := by
  unfold Parisi.TSCharactersToWaveStatement
  intro hchar
  unfold Parisi.TSCharacterStatement at hchar
  unfold Parisi.TSWaveStatement
  intro d L k
  have hw : ∀ (k x : Torus d L),
      Parisi.Spatial.wave k x = ZMod.piAddChar L.val k x :=
    fun k x => hchar d L k x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hw, ZMod.piAddChar_zero_right]
  · rw [hw, ZMod.piAddChar_symm, ZMod.piAddChar_zero_right]
  · intro x
    rw [hw, hw]
    exact (ZMod.star_piAddChar _ _ _).symm
  · intro x
    rw [hw, hw]
    exact AddChar.map_neg_eq_conj _ _
  · intro x y
    rw [hw, hw, hw, sub_eq_add_neg, AddChar.map_add_eq_mul]

end Parisi.TorusSpectrum.Proofs
