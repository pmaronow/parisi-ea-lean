module
public import Parisi.FiniteRecursion.Statements.Blocks
public import Parisi.FiniteRecursion.Assembly.Rows

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

theorem sampleBlocks_of_conditionings (rep : ReplicasStatement)
    (obs : ObservationMeasurableStatement) (draw : DrawMeasurableStatement)
    (fr : FrozenStatement) (maps : SampleMapsStatement) (kernel : SampleKernelStatement)
    (expand : ArrayExpandStatement) (lead : LeadingStatement) (priv : PrivateTestStatement)
    (pairs : PairsStatement) (pairTest : PairTestStatement) (mix : MixtureExpandStatement)
    (swap : ChangeOrderStatement) : SampleBlocksStatement := by
  intro p r n m q hq
  ext s hs
  rw [expand rep maps kernel p r n m q s hs, mix rep maps p r n m q (draw obs p r q) s hs]
  obtain ⟨hm, heq⟩ := priv obs p r n q s hs
  refine Eq.trans ?_ ((swap rep maps r n m (privateTest p q s) hm).trans ?_)
  · apply lintegral_congr
    intro w
    rw [lead rep fr p r n q hq s w]
    exact lintegral_congr heq
  · exact lintegral_congr fun D => (pairTest obs pairs p r n q s hs D).symm

theorem blocks_of_sample (cl : CascadeClassificationStatement)
    (weightsOK : WeightMeasurableStatement) (obs : ObservationMeasurableStatement)
    (draw : DrawMeasurableStatement) (blocks : SampleBlocksStatement) : BlocksStatement := by
  intro p ν r q hq
  refine ⟨weightsOK r _, draw obs p r q, ?_⟩
  intro n _
  rw [← cl.2.2.2 ν r q hq]
  exact blocks p r n _ q hq.1

end Parisi.FiniteRecursion
