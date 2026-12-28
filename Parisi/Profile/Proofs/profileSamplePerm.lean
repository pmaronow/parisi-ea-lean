module
public import Parisi.Profile.Statements.Arrays

namespace Parisi.Profile.Proofs

open MeasureTheory ProbabilityTheory

private theorem replicas_toMeasure_eq {Y : Type} [MeasurableSpace Y] (G : Parisi.Law Y) :
    (Parisi.replicas G).toMeasure = Measure.infinitePi (fun _ : ℕ => G.toMeasure) :=
  rfl

private theorem reindex_eq_piCongrLeft {Y : Type} [MeasurableSpace Y] (e : Equiv.Perm ℕ) :
    (fun σ : ℕ → Y => fun i => σ (e i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ => Y) e.symm) := by
  funext σ i
  have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : ℕ => Y) σ (e i)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

private theorem replicas_perm {Y : Type} [MeasurableSpace Y] (e : Equiv.Perm ℕ)
    (G : Parisi.Law Y) :
    ((Parisi.replicas G).toMeasure).map (fun σ : ℕ → Y => fun i => σ (e i)) =
      (Parisi.replicas G).toMeasure := by
  have hprod : (Measure.infinitePi fun _ : ℕ => G.toMeasure).map
      (⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ => Y) e.symm)) =
        Measure.infinitePi fun _ : ℕ => G.toMeasure :=
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => G.toMeasure) e.symm
  rw [reindex_eq_piCongrLeft e, replicas_toMeasure_eq, hprod]

private theorem measurable_reindex {Y : Type} [MeasurableSpace Y] (e : Equiv.Perm ℕ) :
    Measurable (fun σ : ℕ → Y => fun i => σ (e i)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)

public theorem profileSamplePerm : Parisi.profileSamplePermStatement := by
  intro V _ P hrep e
  have hT : Measurable (fun σ : ℕ → Parisi.Spin V => fun i => σ (e i)) :=
    measurable_reindex e
  have hK : Measurable (fun G : Parisi.Law (Parisi.Spin V) => (Parisi.replicas G).toMeasure) :=
    measurable_subtype_coe.comp hrep
  refine Measure.ext fun s hs => ?_
  unfold Parisi.profileSample
  rw [Measure.map_apply hT hs, Measure.bind_apply (hT hs) hK.aemeasurable,
    Measure.bind_apply hs hK.aemeasurable]
  apply lintegral_congr
  intro G
  have h := congrArg (fun m : Measure (ℕ → Parisi.Spin V) => m s) (replicas_perm e G)
  rw [Measure.map_apply hT hs] at h
  exact h

end Parisi.Profile.Proofs
