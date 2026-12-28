module
public import Parisi.WindowTransfer.Statements.Criterion

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Contracts

theorem wtDiagIntegral : WTDiagIntegralStatement := by
  intro k Λ g
  have h : Measurable (fun R : Arr => fun _ : Fin k => R) := by fun_prop
  rw [diagLaw, ProbabilityMeasure.toMeasure_map]
  exact integral_map h.aemeasurable g.continuous.measurable.aestronglyMeasurable

theorem wtJointCriterion_of_transport (ht : WTTestTransportStatement) (hd : WTDiagIntegralStatement)
    (hw : WeakLawsStatement) (hr : ReplicasStatement) : WTJointCriterionStatement := by
  intro k S hS P A Λ
  have h := fun d => hr.2.2.2.2.1 (S d) k (A d) (P d)
  let μ : Dim → Law (Fin k → Arr) := fun d => ⟨windowJoint (A d) (P d), (h d).1⟩
  have hi : ∀ d (g : C(Fin k → Arr, ℝ)), (∫ R, g R ∂(μ d).toMeasure) =
      average (P d) (fun σ => g fun l => window (A d l) σ) :=
    fun d g => ((h d).2 g).2
  have hall : jointConvergence P A Λ ↔ WeakTests μ (diagLaw k Λ) := by
    unfold WeakTests jointConvergence
    simp_rw [hi]
  exact hall.trans ((hw.2.1 1 k μ (diagLaw k Λ)).trans (ht k S P A Λ μ hi (hd k Λ)))

theorem wtSingleton_of_criterion (hc : WTJointCriterionStatement) : WTSingletonStatement := by
  intro S hS P A Λ h n f
  let g : C(Fin 1 → Block 1 n, ℝ) := ⟨fun Y => f (Y 0), f.continuous.comp (continuous_apply 0)⟩
  exact (hc 1 S P (fun d _ => A d) Λ).mp h n g

end Parisi
