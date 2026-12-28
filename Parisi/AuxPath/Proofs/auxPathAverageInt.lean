module
public import Parisi.AuxPath.Statements.Density

namespace Parisi.AuxPath.Proofs

open MeasureTheory
open Parisi.Spatial

private theorem profileEnergy_measurable' (p : Parameters) (d : Dim) (L : Side) :
    Measurable (fun ω : Noise (Torus d L) => profileEnergy p (torusK d L) ω) := by
  refine measurable_pi_iff.2 fun σ => ?_
  unfold profileEnergy amplitudeEnergy
  exact Finset.measurable_sum _ fun e _ => ((measurable_pi_apply e).const_mul _).mul_const _

private theorem baseLaw_isProb' (d : Dim) (L : Side) :
    IsProbabilityMeasure (baseLaw d L (depth d)) := by
  unfold baseLaw
  infer_instance

public theorem auxPathAverageInt : Parisi.auxPathAverageIntStatement := by
  unfold Parisi.auxPathAverageIntStatement
  intro hFlat hMeas hInt p d L hA s F b hF
  have := baseLaw_isProb' d L
  obtain ⟨hb, hmeasF, hbd⟩ := hF

  have hsec : ∀ ω : Noise (Torus d L),
      Measurable (fun q : Spatial.Path d L × Cube d L => F ω q.1 q.2) := fun ω =>
    hmeasF.comp ((measurable_const : Measurable fun _ : Spatial.Path d L × Cube d L => ω).prodMk
      measurable_id)
  have hallow : ∀ ω : Noise (Torus d L), allowed (F ω) b := fun ω => by
    unfold allowed
    exact ⟨hb, hsec ω, fun w σ => hbd ω w σ⟩

  have hfl : ∀ ω : Noise (Torus d L),
      flatMass (profileEnergy p (torusK d L) ω) s (depth d) 0 := fun ω =>
    (hFlat d L hA (profileEnergy p (torusK d L) ω) s (depth d) le_rfl 0).1

  have hinner : ∀ ω : Noise (Torus d L),
      Integrable (fun w => weight (profileEnergy p (torusK d L) ω) s (depth d) 0 (F ω) w)
        (baseLaw d L (depth d)) := fun ω =>
    (hInt hMeas d L hA (profileEnergy p (torusK d L) ω) s (depth d) le_rfl 0 (hfl ω) (F ω) b
      (hallow ω)).1
  have hbound : ∀ ω : Noise (Torus d L),
      ∫ w, |weight (profileEnergy p (torusK d L) ω) s (depth d) 0 (F ω) w|
        ∂baseLaw d L (depth d) ≤ b := fun ω =>
    (hInt hMeas d L hA (profileEnergy p (torusK d L) ω) s (depth d) le_rfl 0 (hfl ω) (F ω) b
      (hallow ω)).2

  have hJ : Measurable (fun q : Noise (Torus d L) × Spatial.Path d L =>
      weight (profileEnergy p (torusK d L) q.1) s (depth d) 0 (F q.1) q.2) :=
    hMeas d L hA s (depth d) le_rfl (Noise (Torus d L))
      (fun ω => profileEnergy p (torusK d L) ω) (fun _ => 0) F
      (profileEnergy_measurable' p d L) measurable_const hmeasF

  have hJn : StronglyMeasurable (fun q : Noise (Torus d L) × Spatial.Path d L =>
      ‖weight (profileEnergy p (torusK d L) q.1) s (depth d) 0 (F q.1) q.2‖) :=
    hJ.norm.stronglyMeasurable
  rw [integrable_prod_iff hJ.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun ω => hinner ω, ?_⟩
  refine Integrable.mono' (integrable_const b) ?_ (ae_of_all _ fun ω => ?_)
  · exact (hJn.integral_prod_right').aestronglyMeasurable
  · have hnn : 0 ≤ ∫ y, ‖weight (profileEnergy p (torusK d L) ω) s (depth d) 0 (F ω) y‖
        ∂baseLaw d L (depth d) := integral_nonneg fun _ => norm_nonneg _
    show ‖∫ y, ‖weight (profileEnergy p (torusK d L) ω) s (depth d) 0 (F ω) y‖
        ∂baseLaw d L (depth d)‖ ≤ b
    rw [Real.norm_of_nonneg hnn]
    simpa only [Real.norm_eq_abs] using hbound ω

end Parisi.AuxPath.Proofs
