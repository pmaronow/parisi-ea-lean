module
public import Parisi.StarGeometry.Statements.Walsh

namespace Parisi.StarGeometry.Proofs

open Parisi Parisi.Spatial

private lemma abs_sign_one (s : Bool) : |Parisi.sign s| = 1 := by
  unfold Parisi.sign
  cases s <;> simp

private lemma abs_character_one {d : Dim} {L : Side} (T : Finset (Torus d L))
    (s : Spin (Torus d L)) : |Parisi.Spatial.character T s| = 1 := by
  unfold Parisi.Spatial.character
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one (fun z _ => abs_sign_one (s z))

private lemma first_sgWalsh {d : Dim} {L : Side} {m : ℕ} (T : Fin m → Finset (Torus d L)) :
    First m (sgWalsh T) := by
  intro σ τ h
  unfold sgWalsh
  exact Finset.prod_congr rfl (fun j _ => by rw [h j.val j.isLt])

public theorem sgWalshTest : Parisi.sgWalshTestStatement := by
  intro d L m T
  refine ⟨first_sgWalsh T, fun σ => ?_⟩
  unfold sgWalsh
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one (fun j _ => abs_character_one _ _)

end Parisi.StarGeometry.Proofs
