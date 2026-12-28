module
public import Parisi.FiniteRecursion.Statements.Mark

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

theorem markValue_of_envelope (mark : CascadeMarkingStatement)
    (term : TerminalBoundStatement) (mgf : NormalMomentStatement)
    (env : CoshEnvelopeStatement) : MarkValueStatement := by
  intro r m d hm u
  obtain ⟨h, _, _, hi, he⟩ := mark r m hm ℝ (normals r) (offer d u) (env term mgf r d u)
  exact ⟨h.mono fun _ hz => hz.2, hi, he⟩

theorem markTilt_of_envelope (mark : CascadeMarkingStatement)
    (mgf : NormalMomentStatement) (env : LinearEnvelopeStatement) : MarkTiltStatement := by
  intro r m d hm c
  obtain ⟨h, hmass, _, hi, he⟩ := mark r m hm ℝ (normals r) (tilt d c) (env mgf r d c)
  exact ⟨h, hmass, hi, he⟩

theorem linearMean_of_rec (marks : MarkTiltStatement) (cons : ConsLinearStatement)
    (mgf : NormalMomentStatement) (step : LinearStepStatement)
    (recEq : LinearRecStatement) : LinearMeanStatement := by
  intro r m d hm hd
  obtain ⟨_, _, hi, he⟩ := marks r m d hm 1
  exact ⟨hi, he.trans (recEq cons mgf step r m d hm hd)⟩

end Parisi.FiniteRecursion
