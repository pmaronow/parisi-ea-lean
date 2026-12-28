module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private lemma projTilt_density {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (w : X → ℝ) (hw : Measurable w) (hnn : ∀ x, 0 ≤ w x)
    (hint : Integrable w μ) (h1 : ∫ x, w x ∂μ = 1) :
    ∃ Q : ProbabilityMeasure X,
      Q.toMeasure = μ.withDensity (fun x => ENNReal.ofReal (w x)) ∧
      ∀ F : X → ℝ, Integrable F Q.toMeasure →
        Integrable (fun x => w x * F x) μ ∧
        ∫ x, w x * F x ∂μ = ∫ x, F x ∂Q.toMeasure := by
  have hf : Measurable (fun x => ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp hw
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) < ⊤ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hnn' : 0 ≤ᵐ[μ] w := Filter.Eventually.of_forall hnn
  have hpt : ∀ x, (ENNReal.ofReal (w x)).toReal = w x :=
    fun x => ENNReal.toReal_ofReal (hnn x)
  have hmass : (μ.withDensity fun x => ENNReal.ofReal (w x)) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn', h1, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (w x)) :=
    ⟨hmass⟩
  refine ⟨⟨μ.withDensity fun x => ENNReal.ofReal (w x), hprob⟩, rfl, ?_⟩
  intro F hF
  have hI : Integrable (fun x => (ENNReal.ofReal (w x)).toReal • F x) μ :=
    (integrable_withDensity_iff_integrable_smul' hf hlt).1 hF
  have hsmul : (fun x => (ENNReal.ofReal (w x)).toReal • F x) = fun x => w x * F x := by
    funext x
    rw [hpt x, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hsmul] at hI
    exact hI
  · have hE := integral_withDensity_eq_integral_toReal_smul hf hlt F
    rw [hsmul] at hE
    exact hE.symm

private lemma projTilt_weight_nonneg {d : Parisi.Dim} {L : Parisi.Side} (p : Parisi.Parameters)
    (z : Parisi.Spatial.Inputs d L → ℝ) :
    0 ≤ Parisi.auxPathProjWeight (d := d) (L := L) p z := by
  unfold Parisi.auxPathProjWeight
  positivity

public theorem auxPathProjTilt : Parisi.auxPathProjTiltStatement := by
  intro p d L hc hint hone
  have : Finite (Parisi.Spatial.Inputs d L) := inferInstance
  have : IsProbabilityMeasure (Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure :=
    (Parisi.iid (Parisi.Spatial.Inputs d L)).2
  obtain ⟨Q, hQ, hW⟩ :=
    projTilt_density (Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure
      (Parisi.auxPathProjWeight (d := d) (L := L) p) hc.measurable
      (fun z => projTilt_weight_nonneg (d := d) (L := L) p z) hint hone
  refine ⟨Q, hQ, ?_⟩
  exact hW

end Parisi.AuxPath.Proofs
