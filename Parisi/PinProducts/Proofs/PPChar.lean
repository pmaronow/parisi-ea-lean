module
public import Parisi.PinProducts.Statements.Observables

namespace Parisi.PinProducts.Proofs

open Parisi

private lemma abs_sign_eq_one (s : Bool) : |Parisi.sign s| = 1 := by
  unfold Parisi.sign
  split_ifs <;> norm_num

private lemma abs_character_eq_one {d : Dim} {L : Side} (T : Finset (Torus d L))
    (σ : Spin (Torus d L)) : |Spatial.character T σ| = 1 := by
  unfold Spatial.character
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun z _ => abs_sign_eq_one (σ z)

private lemma abs_test_le_one {d : Dim} {L : Side} (B T : Finset (Torus d L))
    (σ : Spin (Torus d L)) : |PP.test B T σ| ≤ 1 := by
  unfold PP.test
  split_ifs
  · exact le_of_eq (abs_character_eq_one T σ)
  · simp

public theorem PPChar : Parisi.PPCharStatement := by
  intro d L T σ
  exact ⟨abs_character_eq_one T σ, fun B => abs_test_le_one B T σ⟩

end Parisi.PinProducts.Proofs
