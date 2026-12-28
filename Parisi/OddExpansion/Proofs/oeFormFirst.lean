module
public import Parisi.OddExpansion.Statements.Finite

@[expose] public section
namespace Parisi.OddExpansion.Proofs

open Parisi.Spatial

private theorem move_agree_first {d : Parisi.Dim} {L : Parisi.Side} {n : ℕ}
    {σ τ : Parisi.Spatial.Config d L} (h : ∀ i < n, σ i = τ i) (x : Parisi.Torus d L) :
    ∀ i < n, ∀ z : Parisi.Torus d L,
      Parisi.Spatial.move σ x i z = Parisi.Spatial.move τ x i z := by
  intro i hi z
  show σ i (x + z) = τ i (x + z)
  rw [h i hi]

private theorem atom_first_of_atSites {d : Parisi.Dim} {L : Parisi.Side} {n : ℕ}
    {σ τ : Parisi.Spatial.Config d L} (h : ∀ i < n, σ i = τ i) (x : Parisi.Torus d L)
    (a : Parisi.Spatial.Atom d L) (ha : Parisi.Spatial.AtSites n a.offsets a.test) :
    a.test (Parisi.Spatial.move σ x) = a.test (Parisi.Spatial.move τ x) := by
  unfold Parisi.Spatial.AtSites at ha
  exact ha (Parisi.Spatial.move σ x) (Parisi.Spatial.move τ x)
    (fun i hi y _ => move_agree_first h x i hi y)

private theorem formValue_first {d : Parisi.Dim} {L : Parisi.Side} {n R : ℕ}
    (G : Parisi.Spatial.Form d L) (hG : G.Valid n R) : Parisi.Spatial.FieldFirst n G.value := by
  unfold Parisi.Spatial.FieldFirst Parisi.Spatial.First
  intro x σ τ h
  unfold Parisi.Spatial.Form.Valid at hG
  have hmap : ∀ a ∈ G.atoms,
      a.scalar * a.test (Parisi.Spatial.move σ x) = a.scalar * a.test (Parisi.Spatial.move τ x) := by
    intro a ha
    rw [atom_first_of_atSites h x a (hG a ha).2.1]
  show (G.atoms.map (fun a => a.scalar * a.test (Parisi.Spatial.move σ x))).sum =
    (G.atoms.map (fun a => a.scalar * a.test (Parisi.Spatial.move τ x))).sum
  exact congrArg List.sum (List.map_congr_left hmap)

public theorem oeFormFirst : Parisi.oeFormFirstStatement := by
  intro d L G n R hG
  exact formValue_first G hG

end Parisi.OddExpansion.Proofs
