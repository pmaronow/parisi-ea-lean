module
public import Parisi.AuxKernel.Statements.Labels

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory
open Parisi Parisi.Cascade OAI.IsingPerceptron

private lemma akRow_map (r : ℕ) (m : Fin r → ℝ) (b : ℕ → ℝ)
    (hrec : MeasurePreserving (akPack r) (forestLaw m).toMeasure
      (labeledCascadeLaw r b).toMeasure) :
    (Measure.infinitePi fun _ : ℕ => (forestLaw m).toMeasure).map
        (fun x : ℕ → Forest r => fun k => akPack r (x k)) =
      Measure.infinitePi fun _ : ℕ => (labeledCascadeLaw r b).toMeasure := by
  have h := Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => (forestLaw m).toMeasure)
    (f := fun _ : ℕ => akPack r) (fun _ => hrec.measurable)
  beta_reduce at h
  rw [h, hrec.map_eq]

private lemma akGrid_map (r : ℕ) (m : Fin r → ℝ) (b : ℕ → ℝ)
    (hrec : MeasurePreserving (akPack r) (forestLaw m).toMeasure
      (labeledCascadeLaw r b).toMeasure) :
    (akChildrenLaw m).map (fun F : ℕ → ℕ → Forest r => fun j k => akPack r (F j k)) =
      Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ =>
        (labeledCascadeLaw r b).toMeasure := by
  have hrowm : Measurable (fun x : ℕ → Forest r => fun k => akPack r (x k)) :=
    Measurable.of_eval (fun _ => hrec.measurable.comp (measurable_pi_apply _))
  have h := Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => Measure.infinitePi fun _ : ℕ => (forestLaw m).toMeasure)
    (f := fun _ : ℕ => fun x : ℕ → Forest r => fun k => akPack r (x k))
    (fun _ => hrowm)
  beta_reduce at h
  unfold akChildrenLaw
  rw [h]
  congr 1
  funext j
  exact akRow_map r m b hrec

public theorem AKPackStep : Parisi.AKPackStepStatement := by
  intro r m b hroot hsplit hrec
  have hrowm : Measurable (fun x : ℕ → Forest r => fun k => akPack r (x k)) :=
    Measurable.of_eval (fun _ => hrec.measurable.comp (measurable_pi_apply _))
  have hGm : Measurable (fun F : ℕ → ℕ → Forest r => fun j k => akPack r (F j k)) :=
    Measurable.of_eval (fun _ => hrowm.comp (measurable_pi_apply _))
  have hcomp : akPack (r+1) =
      (Prod.map id (fun F : ℕ → ℕ → Forest r => fun j k => akPack r (F j k))) ∘
        (fun ω : Forest (r+1) => ((akSplit ω).1, akChildren (akSplit ω).2)) := by
    funext ω
    rfl
  have hSm := hsplit.measurable
  have : SFinite (akChildrenLaw (Fin.tail m)) := by
    unfold akChildrenLaw
    infer_instance
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact (measurable_id.prodMap hGm).comp hSm
  · rw [hcomp, ← Measure.map_map (measurable_id.prodMap hGm) hSm, hsplit.map_eq,
      ← Measure.map_prod_map _ _ measurable_id hGm, Measure.map_id, hroot,
      akGrid_map r (Fin.tail m) (fun k => b (k+1)) hrec]
    rfl

end Parisi.AuxKernel.Proofs
