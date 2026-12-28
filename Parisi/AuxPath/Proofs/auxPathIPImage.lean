module
public import Parisi.AuxPath.Statements.IPLog
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Prod

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private theorem prod_coordwise_image {T ι X Y : Type} [MeasurableSpace T] [MeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure T} [IsProbabilityMeasure ν] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → Y} (hg : Measurable g) :
    MeasurePreserving (fun p : T × (ι → X) => (p.1, fun i => g (p.2 i)))
      (ν.prod (Measure.infinitePi fun _ : ι => μ))
      (ν.prod (Measure.infinitePi fun _ : ι => μ.map g)) := by
  have hpi : MeasurePreserving (fun f : ι → X => fun i => g (f i))
      (Measure.infinitePi fun _ : ι => μ) (Measure.infinitePi fun _ : ι => μ.map g) :=
    ⟨Measurable.of_eval (fun i => hg.comp (measurable_pi_apply i)),
      Measure.infinitePi_map_pi (μ := fun _ : ι => μ) (f := fun _ => g) (fun _ => hg)⟩
  exact (MeasurePreserving.id ν).prod hpi

public theorem auxPathIPImage : Parisi.auxPathIPImageStatement := by
  unfold Parisi.auxPathIPImageStatement
  intro d L s hm
  exact prod_coordwise_image (g := Parisi.AuxPath.IP.stepEnergy d L s) hm

end Parisi.AuxPath.Proofs
