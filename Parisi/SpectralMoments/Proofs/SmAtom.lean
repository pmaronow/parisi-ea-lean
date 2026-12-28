module
public import Parisi.SpectralMoments.Statements.Replicas

namespace Parisi.SpectralMoments.Proofs

open MeasureTheory

private theorem smPick_measurable (d : Parisi.Dim) (L : Parisi.Side) :
    Measurable (Parisi.smPick (d := d) (L := L) 0 1) := by
  unfold Parisi.smPick Parisi.sampleAt
  exact measurable_pi_iff.2 (fun j => measurable_pi_apply _)

private theorem cylinder_measurableSet (d : Parisi.Dim) (L : Parisi.Side)
    (t : Parisi.SmPair d L) :
    MeasurableSet (Parisi.smPick (d := d) (L := L) 0 1 ⁻¹' {t}) :=
  measurableSet_preimage (smPick_measurable d L) (measurableSet_singleton t)

private theorem smAtom_measurable (d : Parisi.Dim) (L : Parisi.Side)
    (Q : Parisi.Spatial.Env d L → Parisi.Law (Parisi.Spatial.Config d L)) (hQ : Measurable Q)
    (t : Parisi.SmPair d L) :
    Measurable (fun ω => Parisi.smAtom (Q ω) t) := by
  have hA := cylinder_measurableSet d L t
  have h1 : Measurable (fun ω =>
      (Q ω).toMeasure (Parisi.smPick (d := d) (L := L) 0 1 ⁻¹' {t})) :=
    (Measure.measurable_coe hA).comp (measurable_subtype_coe.comp hQ)
  exact h1.ennreal_toReal

private theorem smAtom_norm_le_one (d : Parisi.Dim) (L : Parisi.Side)
    (μ : Parisi.Law (Parisi.Spatial.Config d L)) (t : Parisi.SmPair d L) :
    ‖Parisi.smAtom μ t‖ ≤ 1 := by
  unfold Parisi.smAtom
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private instance ambient_isProbability (d : Parisi.Dim) (L : Parisi.Side) :
    IsProbabilityMeasure (Parisi.Spatial.ambient d L) := by
  unfold Parisi.Spatial.ambient Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

private theorem smAtom_integrable (d : Parisi.Dim) (L : Parisi.Side)
    (Q : Parisi.Spatial.Env d L → Parisi.Law (Parisi.Spatial.Config d L)) (hQ : Measurable Q)
    (t : Parisi.SmPair d L) :
    Integrable (fun ω => Parisi.smAtom (Q ω) t) (Parisi.Spatial.ambient d L) :=
  Integrable.of_bound (smAtom_measurable d L Q hQ t).aestronglyMeasurable 1
    (ae_of_all _ (fun ω => smAtom_norm_le_one d L (Q ω) t))

public theorem SmAtom : Parisi.SmAtomStatement := by
  unfold Parisi.SmAtomStatement
  intro d L Q hQ t
  exact ⟨smAtom_measurable d L Q hQ t, smAtom_integrable d L Q hQ t⟩

end Parisi.SpectralMoments.Proofs
