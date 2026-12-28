module
public import Parisi.PeriodicApproximation.Statements.Witness

namespace Parisi.PeriodicApproximation.Proofs

open MeasureTheory

private theorem paRepeat_law_measurable {d : Dim} {L : Side}
    (hf : Measurable (paRepeat (d := d) L)) :
    Measurable (fun G : Law (Spin (Torus d L)) => G.map (paRepeat L)) := by
  have hm : Measurable (fun G : Law (Spin (Torus d L)) =>
      (G : Measure (Spin (Torus d L))).map (paRepeat L)) :=
    (Measure.measurable_map _ hf).comp measurable_subtype_coe
  exact Measurable.subtype_mk (p := fun μ : Measure (Spin (Lattice d)) => IsProbabilityMeasure μ)
    (h := fun G => inferInstance) hm

private theorem periodic_snd_eq {p : Parameters} {d : Dim} {L : Side}
    (hΦ : Measurable (fun ω : Disorder d (Torus d L) =>
      (ω ∘ reduceSide L, (gibbs p ω).map fun σ => σ ∘ reduceSide L))) :
    (periodicLaw p d L).toMeasure.map Prod.snd =
      (disorder p d (Torus d L)).toMeasure.map (fun ω => (gibbs p ω).map (paRepeat L)) := by
  show ((disorder p d (Torus d L)).toMeasure.map (fun ω : Disorder d (Torus d L) =>
      (ω ∘ reduceSide L, (gibbs p ω).map fun σ => σ ∘ reduceSide L))).map Prod.snd = _
  exact Measure.map_map measurable_snd hΦ

private theorem finite_repeat_eq {p : Parameters} {d : Dim} {L : Side}
    (hg : Measurable (gibbs (d := d) (L := L) p))
    (hF : Measurable (fun G : Law (Spin (Torus d L)) => G.map (paRepeat L))) :
    (finite p d L).toMeasure.map (fun G => G.map (paRepeat L)) =
      (disorder p d (Torus d L)).toMeasure.map (fun ω => (gibbs p ω).map (paRepeat L)) := by
  show ((disorder p d (Torus d L)).toMeasure.map (gibbs p)).map
    (fun G : Law (Spin (Torus d L)) => G.map (paRepeat L)) = _
  exact Measure.map_map hF hg

public theorem PaMarginal : Parisi.PaMarginalStatement := by
  unfold Parisi.PaMarginalStatement
  intro hs p d L hf
  unfold Parisi.Contracts.SpinKernelStatement at hs
  obtain ⟨hg, hΦ⟩ := hs.2.2.2 p d L
  have hF := paRepeat_law_measurable hf
  exact ⟨hF, (periodic_snd_eq hΦ).trans (finite_repeat_eq hg hF).symm⟩

end Parisi.PeriodicApproximation.Proofs
