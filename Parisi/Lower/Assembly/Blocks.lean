module
public import Parisi.Lower.Statements.Topology
public import Parisi.Lower.Statements.Blocks
public import Parisi.Cascade.Interface
import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Cascade Contracts

theorem lowerBlockData_of_growth (growth : LowerBlockGrowthStatement)
    (kernel : LowerKernelStatement) : LowerBlockDataStatement := by
  intro p C n hn
  refine ⟨kernel p C n, ?_⟩
  intro R h
  have : IsGaussian (blockNormal p R n) := by unfold blockNormal; infer_instance
  have hnorm : Integrable (fun y => ‖y‖) (blockNormal p R n) :=
    IsGaussian.integrable_fun_id.norm
  exact ((integrable_const (Real.log 2 + |h|)).add hnorm).mono'
    (growth n hn h).1.aestronglyMeasurable (ae_of_all _ (growth n hn h).2)

theorem lowerBlockEquality_of_inclusion (inc : LowerInclusionStatement) :
    LowerBlockEqualityStatement := by
  intro p C n R
  unfold blockNormal
  simp only [(inc C).2]

theorem lowerEventuallyBlocks_of_positive (evaluation : CavityEvaluationStatement)
    (gram : LowerEnclosedGramStatement) (pos : LowerTerminalStatement)
    (data : LowerBlockDataStatement) (inc : LowerInclusionStatement)
    (eq : LowerBlockEqualityStatement) (changeBox : LowerBlockChangeStatement) :
    LowerEventuallyBlocksStatement := by
  intro p C ν h
  have unit := (evaluation.1 p 1 le_rfl).2 (rpc ν) (gram C ν).1
  have hpos := (pos h).1.trans_le (unit.2.2.1 h).1
  filter_upwards [eventually_gt_atTop (0 : ℕ), (unit.1 h).eventually (lt_mem_nhds hpos)]
    with n hn hN
  exact ⟨fun R => (data p 1 n hn).2 R h, fun R => (data p C.val n hn).2 R h,
    changeBox p C (rpc ν) n h hn (inc C).1 (eq p C n) hN⟩

theorem lowerEnclosedValue_of_blocks (evaluation : CavityEvaluationStatement)
    (recursion : FiniteRecursionStatement) (gram : LowerEnclosedGramStatement)
    (blocks : LowerEventuallyBlocksStatement) : LowerEnclosedValueStatement := by
  intro p C ν h
  have hC := ((evaluation.1 p C.val C.property).2 (enclosed C ν) (gram C ν).2).1 h
  have h1 := ((evaluation.1 p 1 le_rfl).2 (rpc ν) (gram C ν).1).1 h
  exact (tendsto_nhds_unique_of_eventuallyEq hC h1
    ((blocks p C ν h).mono fun _ hs => hs.2.2.2.2)).trans ((recursion.2 p).2 ν h).1

end Parisi
