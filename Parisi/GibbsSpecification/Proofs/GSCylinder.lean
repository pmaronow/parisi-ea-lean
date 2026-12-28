module
public import Parisi.GibbsSpecification.Statements.Continuity

namespace Parisi.GibbsSpecification.Proofs

open Set Topology

private theorem cylinder_eq_iInter_coord {V : Type} (A : Finset V) (s : Spin A) :
    Parisi.cylinder A s = ⋂ i : A, (fun σ : Spin V => σ i.val) ⁻¹' {s i} := by
  ext σ
  simp [Parisi.cylinder]

private theorem isClopen_coord_singleton {V : Type} (i : V) (b : Bool) :
    IsClopen ((fun σ : Spin V => σ i) ⁻¹' {b}) :=
  (isClopen_discrete ({b} : Set Bool)).preimage (continuous_apply i)

public theorem GSCylinder : Parisi.GSCylinderStatement := by
  unfold Parisi.GSCylinderStatement
  intro d B t
  rw [cylinder_eq_iInter_coord]
  exact isClopen_iInter_of_finite fun i => isClopen_coord_singleton i.val (t i)

end Parisi.GibbsSpecification.Proofs

namespace Parisi

public theorem GSCylinder : Parisi.GSCylinderStatement :=
  Parisi.GibbsSpecification.Proofs.GSCylinder

end Parisi
