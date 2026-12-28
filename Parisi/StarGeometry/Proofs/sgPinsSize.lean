module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

open Parisi Parisi.Spatial

private theorem sgBiUnion_card_le {d : Dim} {L : Side} (m n : ℕ)
    (S : Fin m → Finset (Torus d L)) (h : ∀ j, (S j).card ≤ n+m+1) :
    (Finset.univ.biUnion S).card ≤ m * (n+m+1) := by
  have h1 := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin m)) S (n+m+1)
    (fun a _ => h a)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  exact h1

private theorem sgStarBudget_eq (m n : ℕ) :
    starBudget m n = 2 * (m * (n+m+1)) + 2 := by
  unfold starBudget
  rw [Nat.mul_assoc]

public theorem sgPinsSize : Parisi.sgPinsSizeStatement := by
  intro d L m n S hS
  rw [sgStarBudget_eq]
  unfold Parisi.sgPins
  dsimp only
  have hU := sgBiUnion_card_le (d := d) (L := L) m n S hS
  set U := Finset.univ.biUnion S with hUdef
  have h1 := Finset.card_insert_le (0 : Torus d L)
    (insert (unit d L) (U ∪ U.image (fun x => unit d L - x)))
  have h2 := Finset.card_insert_le (unit d L) (U ∪ U.image (fun x => unit d L - x))
  have h3 := Finset.card_union_le U (U.image (fun x => unit d L - x))
  have h4 := Finset.card_image_le (s := U) (f := fun x => unit d L - x)
  generalize m * (n+m+1) = K at hU ⊢
  omega

end Parisi.StarGeometry.Proofs
