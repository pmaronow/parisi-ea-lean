module
public import Parisi.SingleTransfer.Statements.Endpoints

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private theorem measurable_real_singleton {α : Type} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) :
    Measurable (fun μ : ProbabilityMeasure α => (μ : Measure α).real {a}) := by
  have hs : MeasurableSet ({a} : Set α) := measurableSet_singleton a
  exact ((Measure.measurable_coe hs).comp measurable_subtype_coe).ennreal_toReal

public theorem StAtomMeas : Parisi.StAtomMeasStatement := by
  intro p d L s hA hAtom σ
  obtain ⟨-, -, -, -, -, hCP, -⟩ := hA
  have hC : Measurable ((Parisi.Spatial.auxSpin p (Parisi.torusK d L) (fun _ => s)).conditionPlus ∅) :=
    (hCP (Parisi.torusK d L) (fun _ => s) ∅).1
  have heq : (fun e : Parisi.Spatial.Env d L => Parisi.ST.wt p s e σ) =
      fun e => ((Parisi.Spatial.auxSpin p (Parisi.torusK d L) (fun _ => s)).conditionPlus ∅ e).toMeasure.real {σ} := by
    funext e
    exact (hAtom e σ).symm
  rw [heq]
  exact (measurable_real_singleton σ).comp hC

end Parisi.SingleTransfer.Proofs
