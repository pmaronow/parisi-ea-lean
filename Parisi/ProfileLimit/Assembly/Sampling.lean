module
public import Parisi.ProfileLimit.Statements.Sampling
public import Parisi.Core.Interface

public section
open MeasureTheory
namespace Parisi
open Contracts

theorem plimSample_of_replicaMap (hr : ReplicasStatement) (hw : WeakLawsStatement)
    (hm : plimLiftMeasurableStatement) (hp : plimReplicaMapStatement)
    (hi : plimSampleIntegrableStatement) (hc : plimChangeAverageStatement) :
    plimSampleStatement := by
  intro V _ P S hS hinv A f
  let F := fun σ => f (window A σ)
  have hF : Continuous F := f.continuous.comp (hr.2.2.2.1 V A).1
  let g : C(Fin 1 → Arr, ℝ) := ⟨fun z => f (z 0), f.continuous.comp (continuous_apply 0)⟩
  have hG := ((hr.2.2.2.2.1 V 1 (fun _ => A) P).2 g).1
  have hiF := hi V (hw.1 (Spin V)).1 F hF hG
  obtain ⟨hpush, hsamp⟩ := hm (Spin V) S hS
  exact hc V P S F hS hpush hsamp (hp (Spin V) S hS) hinv hiF.1 (hiF.2 P)

end Parisi
