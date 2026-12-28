module
public import Parisi.PeriodicApproximation.Statements.Projection

open MeasureTheory

namespace Parisi.PeriodicApproximation.Proofs

theorem paRepeat_measurable_aux (d : Dim) (L : Side) :
    Measurable (paRepeat (d := d) L) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (reduceSide L x)

theorem paRepeatAll_measurable_aux (d : Dim) (L : Side) :
    Measurable (paRepeatAll (d := d) L) :=
  measurable_pi_iff.mpr fun i => (paRepeat_measurable_aux d L).comp (measurable_pi_apply i)

theorem replicas_toMeasure_aux {X : Type} [MeasurableSpace X] (G : Law X) :
    (replicas G).toMeasure = Measure.infinitePi fun _ : ℕ => G.toMeasure :=
  rfl

theorem replicas_map_paRepeat_aux (d : Dim) (L : Side) (G : Law (Spin (Torus d L))) :
    (replicas (G.map (paRepeat L))).toMeasure =
      (replicas G).toMeasure.map (paRepeatAll L) := by
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => G.toMeasure)
    (f := fun _ : ℕ => paRepeat (d := d) L) (fun _ => paRepeat_measurable_aux d L)
  rw [replicas_toMeasure_aux, replicas_toMeasure_aux, ProbabilityMeasure.toMeasure_map]
  exact h.symm

public theorem PaReplicaMap : Parisi.PaReplicaMapStatement := by
  unfold Parisi.PaReplicaMapStatement
  intro d L
  exact ⟨paRepeat_measurable_aux d L, paRepeatAll_measurable_aux d L,
    fun G => replicas_map_paRepeat_aux d L G⟩

end Parisi.PeriodicApproximation.Proofs
