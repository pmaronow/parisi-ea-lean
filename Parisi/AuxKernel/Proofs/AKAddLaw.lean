module
public import Parisi.AuxKernel.Statements.Fields

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem akAddLaw_core {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Law X) (ν : Law Y) (f : X → ℝ) (g : Y → ℝ) (v u : NNReal)
    (hf : MeasurePreserving f μ.toMeasure (gaussianReal 0 v))
    (hg : MeasurePreserving g ν.toMeasure (gaussianReal 0 u)) :
    MeasurePreserving (fun z : X × Y => f z.1 + g z.2) (μ.toMeasure.prod ν.toMeasure)
      (gaussianReal 0 (v + u)) := by
  have hF : MeasurePreserving (fun z : X × Y => f z.1) (μ.toMeasure.prod ν.toMeasure)
      (gaussianReal 0 v) :=
    hf.comp (measurePreserving_fst (μ := μ.toMeasure) (ν := ν.toMeasure))
  have hG : MeasurePreserving (fun z : X × Y => g z.2) (μ.toMeasure.prod ν.toMeasure)
      (gaussianReal 0 u) :=
    hg.comp (measurePreserving_snd (μ := μ.toMeasure) (ν := ν.toMeasure))
  have hInd : IndepFun (fun z : X × Y => f z.1) (fun z : X × Y => g z.2)
      (μ.toMeasure.prod ν.toMeasure) :=
    indepFun_prod hf.measurable hg.measurable
  have hFL : HasLaw (fun z : X × Y => f z.1) (gaussianReal 0 v) (μ.toMeasure.prod ν.toMeasure) :=
    ⟨hF.measurable.aemeasurable, hF.map_eq⟩
  have hGL : HasLaw (fun z : X × Y => g z.2) (gaussianReal 0 u) (μ.toMeasure.prod ν.toMeasure) :=
    ⟨hG.measurable.aemeasurable, hG.map_eq⟩
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hInd hFL hGL
  refine ⟨hF.measurable.add hG.measurable, ?_⟩
  have hsum : (fun z : X × Y => f z.1 + g z.2)
      = (fun z : X × Y => f z.1) + (fun z : X × Y => g z.2) := rfl
  rw [hsum, hmap, add_zero]

public theorem AKAddLaw : Parisi.AKAddLawStatement := by
  intro X Y _ _ μ ν f g v u hf hg
  exact akAddLaw_core μ ν f g v u hf hg

end Parisi.AuxKernel.Proofs
