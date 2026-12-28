module
public import Parisi.AuxPath.Statements.IPIndex

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory OAI.IsingPerceptron
open Parisi.AuxPath.IP

private theorem arrivals_eq_labeledPoisson (a : ℝ) :
    (Cascade.arrivals a).toMeasure =
      labeledPoissonLaw (intensityComponents (powerIntensity a)) := rfl

private theorem root_map (a : ℝ) :
    MeasurePreserving (id : Cascade.Cloud → Cascade.Cloud) (Cascade.arrivals a).toMeasure
      (labeledPoissonLaw (intensityComponents (powerIntensity a))) :=
  ⟨measurable_id, by rw [Measure.map_id]; exact arrivals_eq_labeledPoisson a⟩

private theorem labelForest_zero (b : ℕ → ℝ) :
    MeasurePreserving (labelForest 0) (Cascade.forestLaw (fun i : Fin 0 => b i.val)).toMeasure
      (labeledCascadeLaw 0 b).toMeasure := by
  refine ⟨measurable_const, ?_⟩
  change Measure.map (fun _ => (PUnit.unit : LabeledTree 0))
      (Cascade.forestLaw (fun i : Fin 0 => b i.val)).toMeasure =
    (Measure.dirac (PUnit.unit : PUnit) : Measure (LabeledTree 0))
  rw [Measure.map_const, measure_univ, one_smul]

private theorem nested_map (n : ℕ) (b : ℕ → ℝ)
    (ih : MeasurePreserving (labelForest n) (Cascade.forestLaw (fun i : Fin n => b i.val)).toMeasure
      (labeledCascadeLaw n b).toMeasure) :
    MeasurePreserving (fun F : ℕ → ℕ → Cascade.Forest n => fun a c => labelForest n (F a c))
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ =>
        (Cascade.forestLaw (fun i : Fin n => b i.val)).toMeasure)
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ =>
        (labeledCascadeLaw n b).toMeasure) := by
  have hm : Measurable (labelForest n) := ih.measurable
  have hinner : ∀ _a : ℕ, Measurable (fun y : ℕ → Cascade.Forest n => fun c => labelForest n (y c)) :=
    fun _ => Measurable.of_eval (fun c => hm.comp (measurable_pi_apply c))
  have hstep : ∀ _a : ℕ,
      (Measure.infinitePi fun _ : ℕ => (Cascade.forestLaw (fun i : Fin n => b i.val)).toMeasure).map
        (fun y : ℕ → Cascade.Forest n => fun c => labelForest n (y c)) =
      Measure.infinitePi fun _ : ℕ => (labeledCascadeLaw n b).toMeasure := by
    intro _a
    refine (Measure.infinitePi_map_pi _ (fun _ => hm)).trans ?_
    congr 1
    funext _c
    exact ih.map_eq
  refine ⟨?_, ?_⟩
  · exact Measurable.of_eval (fun a => Measurable.of_eval (fun c =>
      hm.comp ((measurable_pi_apply c).comp (measurable_pi_apply a))))
  · refine (Measure.infinitePi_map_pi _ hinner).trans ?_
    congr 1
    funext a
    exact hstep a

private theorem labelForest_mp (hsplit : auxPathIPSplitStatement)
    (hnodes : auxPathIPNodesStatement) :
    ∀ (n : ℕ) (b : ℕ → ℝ), MeasurePreserving (labelForest n)
      (Cascade.forestLaw (fun i : Fin n => b i.val)).toMeasure
      (labeledCascadeLaw n b).toMeasure := by
  intro n
  induction n with
  | zero => exact fun b => labelForest_zero b
  | succ n ih =>
    intro b
    have hS := hsplit hnodes n (fun i : Fin (n+1) => b i.val)
    have hG := nested_map n (fun j => b (j+1)) (ih (fun j => b (j+1)))
    have hP := (root_map (b 0)).prod hG
    exact hP.comp hS

public theorem auxPathIPForest : Parisi.auxPathIPForestStatement := by
  intro hsplit hnodes n b
  exact labelForest_mp hsplit hnodes n b

end Parisi.AuxPath.Proofs
