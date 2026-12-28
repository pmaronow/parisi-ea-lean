module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

private theorem sgAxis_dist_one (hG : Parisi.Contracts.GeometryStatement)
    (d : Parisi.Dim) (L : Parisi.Side) (j : Parisi.Axis d) :
    Parisi.torusDist (0 : Parisi.Torus d L) (Parisi.axis j) = 1 := by
  have hnb := (((hG d).2.2 L).2.2.2.1 (0 : Parisi.Torus d L)).2 (Parisi.axis j)
  apply hnb.mp
  simp only [Parisi.neighbors, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact Or.inl ⟨j, by simp⟩

private theorem sgTorusDist_self (hG : Parisi.Contracts.GeometryStatement)
    (d : Parisi.Dim) (L : Parisi.Side) :
    Parisi.torusDist (0 : Parisi.Torus d L) 0 = 0 :=
  (((hG d).2.2 L).1.1 (0 : Parisi.Torus d L) 0).mpr rfl

private theorem sgRefs_card (d : Parisi.Dim) (L : Parisi.Side) (n : ℕ)
    (p : Fin n → Parisi.Axis d) (hax : Function.Injective (fun i : Parisi.Axis d =>
      (Parisi.axis i : Parisi.Torus d L))) (hp : Function.Injective p) :
    (Parisi.sgRefs L p).card = n := by
  have hcomp : Function.Injective (fun i : Fin n => (Parisi.axis (p i) : Parisi.Torus d L)) :=
    hax.comp hp
  unfold Parisi.sgRefs
  rw [Finset.card_image_of_injective _ hcomp, Finset.card_univ, Fintype.card_fin]

public theorem sgRefsSize : Parisi.sgRefsSizeStatement := by
  intro hG d L n p hax hp
  refine ⟨sgRefs_card d L n p hax hp, ?_⟩
  intro x hx
  unfold Parisi.sgRefs at hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  have h1 : Parisi.Spatial.radius (Parisi.axis (p i) : Parisi.Torus d L) = 1 :=
    sgAxis_dist_one hG d L (p i)
  refine ⟨h1, ?_⟩
  intro h0
  have h2 : Parisi.Spatial.radius (Parisi.axis (p i) : Parisi.Torus d L) = 0 := by
    unfold Parisi.Spatial.radius
    rw [h0]
    exact sgTorusDist_self hG d L
  rw [h1] at h2
  exact absurd h2 one_ne_zero

end Parisi.StarGeometry.Proofs
