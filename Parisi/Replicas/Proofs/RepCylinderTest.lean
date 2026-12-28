module
public import Parisi.Replicas.Statements.Cylinders

namespace Parisi.Replicas.Proofs

private theorem spinFin_discrete (V : Type) (A : Finset V) (n : ℕ) :
    DiscreteTopology (Fin n → Parisi.Spin A) := by
  infer_instance

public theorem RepCylinderTest : Parisi.RepCylinderTestStatement := by
  unfold Parisi.RepCylinderTestStatement
  intro V _ A hA n F
  have hdisc : DiscreteTopology (Fin n → Parisi.Spin A) := spinFin_discrete V A n
  have hF : Continuous F := continuous_of_discreteTopology
  have hmap : Continuous (fun s : Fin n → Parisi.Spin V => fun i => Parisi.repSites A (s i)) :=
    continuous_pi fun i => hA.comp (continuous_apply i)
  exact hF.comp hmap

end Parisi.Replicas.Proofs
