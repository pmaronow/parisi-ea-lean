module
public import Parisi.StarGeometry.Statements.Design
public import Parisi.StarGeometry.Statements.Moments
public import Parisi.StarGeometry.Statements.Walsh

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

def sgMomentBoundStatement : Prop :=
  GeometryStatement → ReplicasStatement →
  ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (B : Finset (Torus d L)) (j : ℕ),
    0 < C → 1 ≤ Real.log d.val → 0 ∈ B → unit d L ∈ B → productTransfer p C B →
    evenDiff p B j ≤ sgRate (2*(C+1)) (Real.log d.val) B.card j

def sgReferenceBoundStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (m n : ℕ)
    (B W : Finset (Torus d L)) (S : Fin m → Finset (Torus d L)),
    0 < C → 1 ≤ Real.log d.val → starFootprint m n B W →
    (∀ T : Fin m → Finset (Torus d L), (∀ j, T j ⊆ W) → Blocks B S T) →
    productTransfer p C B →
    referenceBound p m B W (sgRate (2*(C+1)) (Real.log d.val) (starBudget m n) 0)

end Parisi
