module
public import Parisi.FiniteRecursion.Statements.Identification

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

theorem rootValue_of_mark (mark : MarkValueStatement) (tilts : MarkTiltStatement)
    (obs : ObservationMeasurableStatement) (mgf : NormalMomentStatement)
    (gap : GapFactsStatement) (noise : NoiseMomentStatement)
    (signs : TwoSignsStatement) (split : MassSplitStatement) (atLog : LogAtStatement) :
    RootValueStatement := by
  intro p r m q hm hq h x
  have hg := fun c => (tilts r m (gaps p q) hm c).1
  have hlog : (fun wz => obsLog p q h (x,wz)) =ᵐ[tree m]
      (fun wz => logMass (gaps p q) (shifted p q h x) wz + lastVar p q / 2) := by
    filter_upwards [hg 1, hg (-1)] with wz hp hn
    apply atLog signs split
    intro c hc
    have ht : GoodTilt (gaps p q) c wz := by
      rcases hc with he | he
      · exact he.symm ▸ hp
      · change c = -1 at he
        exact he.symm ▸ hn
    exact ⟨ht, noise obs mgf gap p r q hq (x,wz) c ht⟩
  obtain ⟨_, hi, hv⟩ := mark r m (gaps p q) hm (shifted p q h x)
  rw [integral_congr_ae hlog, integral_add hi (integrable_const _), hv,
    integral_const, probReal_univ, one_smul]
  rfl

theorem rootAverage_of_blocks (ev : CavityEvaluationStatement)
    (cl : CascadeClassificationStatement) (atoms : AtomicApproximationStatement)
    (blocks : BlocksStatement) (root : RootValueStatement) (pull : RootIntegralStatement) :
    RootAverageStatement := by
  intro p ν r q hq h
  obtain ⟨_, hd, hb⟩ := blocks p ν r q hq
  obtain ⟨_, hi, hv⟩ := ev.2 p 1 le_rfl (rpc ν) _ (cl.1 ν).1.1 hb h
  obtain ⟨hi', hv'⟩ := pull root p r _ q (atoms.2.2 ν r q hq) hq.1 hd h hi
  exact ⟨hi', hv.trans hv'⟩

theorem atomicValue_of_recursion (atoms : AtomicApproximationStatement)
    (ss : ScalarSmoothingStatement) (gap : GapFactsStatement)
    (term : TerminalBoundStatement) (cons : ConsLinearStatement)
    (step : CoshStepStatement) (lip : RecLipschitzStatement) (recStep : RecStepsStatement)
    (cells : AtomStepsStatement) (avg : RootAverageStatement) : AtomicValueStatement := by
  intro p ν r q hq
  obtain ⟨left, mid, top⟩ := cells p ν r q hq
  have h := recStep ss cons step (lip term ss cons step) r _ _ (atoms.2.2 ν r q hq)
    (gap p r q hq.1).2.2.1 (fun i => value p ν (q i).val) (lastVar p q / 2) mid top
  change value p ν (q 0).val = _ at h
  rw [left, h]
  funext u
  rw [smooth, ite_eq_left rfl]
  exact (avg p ν r q hq u).2

end Parisi.FiniteRecursion
