module
public import Parisi.VarianceSplit.Statements.Fixed

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Parisi.Contracts

theorem vsFixedMean_of_replicas (hr : ReplicasStatement) : vsFixedMeanStatement := by
  intro V _ A G f
  have hw := (hr.2.2.2.1 V A).1
  have he : Continuous (fun R : Arr => R 0 1) := continuous_apply_apply 0 1
  exact integral_map_of_stronglyMeasurable (he.comp hw).measurable
    f.continuous.stronglyMeasurable

theorem vsFixedSquare_of_pairFactor (hr : ReplicasStatement)
    (hm : vsFixedMeanStatement) (hp : vsPairFactorStatement) : vsFixedSquareStatement := by
  intro V _ A G f
  let b : (Fin 2 → Spin V) → ℕ → Spin V := fun s n => s (if n = 0 then 0 else 1)
  have hb : Continuous b := continuous_pi fun _ => continuous_apply _
  have he : Continuous (fun R : Arr => R 0 1) := continuous_apply_apply 0 1
  have hw := (hr.2.2.2.1 V A).1
  let F : C(Fin 2 → Spin V, ℝ) :=
    ⟨fun s => f (window A (b s) 0 1), f.continuous.comp (he.comp (hw.comp hb))⟩
  rw [hm V A G f]
  exact (hp hr V G F).symm

theorem vsConditionalMoments_of_evaluation (hr : ReplicasStatement) (hw : WeakLawsStatement)
    (he : vsEvaluationIntegrableStatement) : vsConditionalMomentsStatement := by
  intro V _ P A f
  have h := he (hw.1 Signed).1 _ P (conditional A) (hr.2.2.2.1 V A).2.1
  have hm := h f
  have hs := h ⟨fun x => f x ^ 2, f.continuous.pow 2⟩
  exact ⟨hm.1, hs.1, hm.2.1, hs.2.1, hm.2.2⟩

end Parisi
