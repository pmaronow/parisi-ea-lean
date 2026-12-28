module
public import Parisi.GrowingComparison.Statements.Root

namespace Parisi.GrowingComparison.Proofs

open Parisi Parisi.Spatial

private theorem gcAtom_term {d : Dim} {L : Side} (c : ℝ) (σ : Config d L) (x z : Torus d L) :
    (gcAtom c z).scalar * (gcAtom c z).test (move σ x) = c * u σ 0 1 (x + z) := rfl

private theorem gcPart_sum {d : Dim} {L : Side} (c : ℝ) (σ : Config d L) (x : Torus d L)
    (s : Finset (Torus d L)) :
    ((s.toList.map (gcAtom c)).map (fun a => a.scalar * a.test (move σ x))).sum =
      c * ∑ z ∈ s, u σ 0 1 (x + z) := by
  rw [List.map_map]
  have h : ((fun a : Atom d L => a.scalar * a.test (move σ x)) ∘ gcAtom c) =
      fun z => c * u σ 0 1 (x + z) := by
    funext z
    exact gcAtom_term c σ x z
  rw [h, Finset.sum_map_toList, Finset.mul_sum]

private theorem gcDiffForm_value {d : Dim} {L : Side} (A B : Finset (Torus d L)) (t : ℝ)
    (σ : Config d L) (x : Torus d L) :
    (gcDiffForm A B t).value σ x =
      t * ((∑ z ∈ A, u σ 0 1 (x + z)) - ∑ z ∈ B, u σ 0 1 (x + z)) := by
  unfold gcDiffForm Form.value
  simp only [List.map_append, List.sum_append]
  rw [gcPart_sum t σ x A, gcPart_sum (-t) σ x B]
  ring

public theorem gcFormValue : Parisi.gcFormValueStatement := by
  unfold Parisi.gcFormValueStatement
  intro d L A B t σ x
  exact gcDiffForm_value A B t σ x

end Parisi.GrowingComparison.Proofs
