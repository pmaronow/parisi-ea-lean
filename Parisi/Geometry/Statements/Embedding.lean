module
public import Parisi.Model.Public

@[expose] public section
namespace Parisi
open Filter

def GeoResidueTailStatement : Prop :=
  ∀ (d : Dim) (A : Finset (Lattice d)), ∀ᶠ k : ℕ in atTop,
    Set.InjOn (reduceSide (d := d) ⟨k + 3, Nat.le_add_left 3 k⟩) (A : Set (Lattice d))

def GeoEmbeddingStatement : Prop :=
  ∀ (d : Dim) (A : Finset (Lattice d)), ∀ᶠ L : Side in atTop,
    Set.InjOn (reduceSide (d := d) L) (A : Set (Lattice d))

end Parisi
