module
public import Parisi.FiniteRecursion.Statements.Rows

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

theorem frozen_of_rows (normalLaw : NormalRealizationStatement)
    (gapsOK : GapFactsStatement) (depth : DepthStatement) (parts : PickStatement)
    (joint : PackStatement) (read : ReadRowsStatement)
    (pair : RowPairStatement) (cov : CovarianceStatement) : FrozenStatement := by
  intro p r n q hq α
  let a := leading n α
  let A := Matrix.of fun i j : Fin n => p.t * (leafArray q α i.val j.val).val
  have hcov := cov depth pair gapsOK p r n q hq α
  have h := ((normalLaw (Fin n)).2 (Columns a) A (row p q a) hcov).2
  obtain ⟨hp, he⟩ := joint parts r n a
  obtain ⟨hm, hr⟩ := read p r n q a
  change _ = (gaussianInputs r n).toMeasure.map
    (fun v => observation p q v.1 v.2.1 a v.2.2)
  refine h.symm.trans ?_
  change (iid (Columns a)).toMeasure.map (matrixRead p q a) = _
  rw [← he, Measure.map_map hm hp]
  exact congrArg (Measure.map · (gaussianInputs r n).toMeasure) (funext hr)

end Parisi.FiniteRecursion
