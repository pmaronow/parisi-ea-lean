module
public import Parisi.FiniteRecursion.Statements.Closure
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

theorem continuousCavity_of_classification (cl : CascadeClassificationStatement)
    (ev : CavityEvaluationStatement) : CavityContinuousStatement := by
  intro p h
  exact ((ev.1 p 1 le_rfl).1 h).comp_continuous cl.2.1 fun ν => (cl.1 ν).1.1

theorem cavityIdentity_of_dense (atoms : AtomicApproximationStatement)
    (cont : CavityContinuousStatement) (scalar : ScalarExtensionStatement)
    (atom : AtomicValueStatement) : CavityIdentityStatement := by
  intro p ν
  funext h
  apply atoms.1.induction (P := fun μ => cavityI p (rpc μ) h = initialValue p μ h)
  · intro μ hμ
    obtain ⟨r,q,hq⟩ := atoms.2.1 μ hμ
    exact congrFun (atom p μ r q hq) h
  · exact isClosed_eq (cont p h) ((scalar p).1 h)

theorem identification_of_extension (atoms : AtomicApproximationStatement)
    (uniq : ExtensionUniqueStatement) (scalar : ScalarExtensionStatement)
    (cav : CavityIdentityStatement) : IdentificationStatement := by
  intro p
  have extPhi : ExtendsRecursion p (phi p) :=
    Classical.epsilon_spec (show ∃ F, ExtendsRecursion p F from ⟨_, scalar p⟩)
  have unique := fun F hF => uniq atoms p F _ hF extPhi
  exact ⟨extPhi, unique, fun ν => (cav p ν).trans (congrFun (unique _ (scalar p)) ν)⟩

theorem tail_of_closed (cl : CascadeClassificationStatement)
    (ev : CavityEvaluationStatement) (atoms : AtomicApproximationStatement)
    (cont : CavityContinuousStatement) (identified : IdentificationStatement)
    (momentCont : MomentContinuousStatement) (atomic : AtomicTailStatement)
    (closed : ClosedTailStatement) : TailStatement := by
  intro p ν h
  have even := ((ev.1 p 1 le_rfl).2 (rpc ν) (cl.1 ν).1.1).2.2.2.1
  have ha : cavityI p (rpc ν) |h| = cavityI p (rpc ν) h := by
    rcases le_total 0 h with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, even]
  have H := closed atoms cont momentCont atomic p ν |h|
  rw [ha, (identified p).2.2 ν] at H
  exact H

theorem domination_of_evaluation (cl : CascadeClassificationStatement)
    (ev : CavityEvaluationStatement) (term : TerminalBoundStatement)
    (identified : IdentificationStatement) : FieldDominationStatement := by
  intro p ν
  rw [← (identified p).2.2 ν]
  have h := (ev.1 p 1 le_rfl).2 (rpc ν) (cl.1 ν).1.1
  refine ⟨h.2.2.2.2.1.continuous, fun x => ?_⟩
  obtain ⟨hl, hu⟩ := h.2.2.1 x
  rw [Real.norm_eq_abs, abs_of_nonneg ((term.2 x).1.trans hl)]
  rw [mul_one] at hu
  exact hu.trans (add_le_add (term.2 x).2 le_rfl)

theorem fieldContinuity_of_dominated (identified : IdentificationStatement)
    (dom : FieldDominationStatement) (bound : BoundIntegrableStatement) :
    FieldContinuityStatement := by
  intro p
  have hm := fun ν => (dom p ν).1.aestronglyMeasurable (μ := field p)
  have hb := fun ν => ae_of_all (field p) (dom p ν).2
  exact ⟨fun ν => (bound p).mono' (hm ν) (hb ν),
    continuous_of_dominated hm hb (bound p) (ae_of_all _ (identified p).1.1)⟩

theorem functionalContinuity_of_penalty (fc : FieldContinuityStatement)
    (pen : PenaltyStatement) : FunctionalContinuityStatement := by
  intro p
  have eqn : functional p = fun ν => fieldAverage p ν - p.t / 2 * penalty ν := by
    funext ν
    rw [(pen.2 ν).2]
    unfold functional fieldAverage field
    ring
  rw [eqn]
  exact (fc p).2.sub (continuous_const.mul pen.1)

theorem recursionUnique_of_identification (identified : IdentificationStatement)
    (fc : FieldContinuityStatement) : Targets.recursion_uniqueStatement := by
  intro p
  exact ⟨(identified p).1, (identified p).2.1, (fc p).1⟩

theorem finiteRecursion_of_extension (identified : IdentificationStatement)
    (unique : Targets.recursion_uniqueStatement) (functionalCont : FunctionalContinuityStatement)
    (tail : TailStatement) : FiniteRecursionStatement := by
  exact ⟨unique, fun p => ⟨functionalCont p, fun ν h =>
    ⟨congrFun ((identified p).2.2 ν) h, tail p ν h⟩⟩⟩

end Parisi.FiniteRecursion
