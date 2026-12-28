module
public import Parisi.ComparisonRecursion.Statements.Expect

namespace Parisi.ComparisonRecursion.Proofs

noncomputable section
open MeasureTheory

private instance ambient_isProbability (d : Parisi.Dim) (L : Parisi.Side) :
    IsProbabilityMeasure (Parisi.Spatial.ambient d L) := by
  unfold Parisi.Spatial.ambient Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

private abbrev stageMeasure (p : Parisi.Parameters) {d : Parisi.Dim} {L : Parisi.Side}
    (K : Parisi.Spatial.Mat d L) (a : Parisi.Spatial.Vec d L)
    (B : Finset (Parisi.Torus d L)) (ω : Parisi.Spatial.Env d L) :
    Measure (ℕ → Parisi.Spin (Parisi.Torus d L)) :=
  (Parisi.replicas ((Parisi.Spatial.auxSpin p K a).conditionPlus B ω)).toMeasure

private theorem crInt_parts {p : Parisi.Parameters} {d : Parisi.Dim} {L : Parisi.Side}
    (hint : Parisi.crIntegrable p d L) (K : Parisi.Spatial.Mat d L) (i : Parisi.Spatial.System)
    (B : Finset (Parisi.Torus d L)) (n : ℕ) (F : Parisi.Spatial.Test d L)
    (hF : Parisi.Spatial.First n F) :
    (∀ ω, Integrable F (stageMeasure p K (Parisi.Spatial.amp d L i ∅) B ω)) ∧
    Integrable (fun ω => ∫ σ, F σ ∂stageMeasure p K (Parisi.Spatial.amp d L i ∅) B ω)
      (Parisi.Spatial.ambient d L) :=
  hint K i B n F hF

private theorem avg_smul {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Ω → Measure X) (amb : Measure Ω) (a : ℝ) (F : X → ℝ) :
    ∫ ω, ∫ σ, a * F σ ∂μ ω ∂amb = a * ∫ ω, ∫ σ, F σ ∂μ ω ∂amb := by
  simp only [integral_const_mul]

private theorem avg_add {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Ω → Measure X) (amb : Measure Ω) (F G : X → ℝ)
    (hF : ∀ ω, Integrable F (μ ω)) (hG : ∀ ω, Integrable G (μ ω))
    (hFO : Integrable (fun ω => ∫ σ, F σ ∂μ ω) amb)
    (hGO : Integrable (fun ω => ∫ σ, G σ ∂μ ω) amb) :
    ∫ ω, ∫ σ, (F σ + G σ) ∂μ ω ∂amb =
      (∫ ω, ∫ σ, F σ ∂μ ω ∂amb) + ∫ ω, ∫ σ, G σ ∂μ ω ∂amb := by
  have h1 : ∀ ω, ∫ σ, (F σ + G σ) ∂μ ω = (∫ σ, F σ ∂μ ω) + ∫ σ, G σ ∂μ ω :=
    fun ω => integral_add (hF ω) (hG ω)
  simp only [h1]
  exact integral_add hFO hGO

private theorem avg_sum {Ω X ι : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Ω → Measure X) (amb : Measure Ω) (s : Finset ι) (F : ι → X → ℝ)
    (hI : ∀ j ∈ s, ∀ ω, Integrable (F j) (μ ω))
    (hO : ∀ j ∈ s, Integrable (fun ω => ∫ σ, F j σ ∂μ ω) amb) :
    ∫ ω, ∫ σ, (∑ j ∈ s, F j σ) ∂μ ω ∂amb =
      ∑ j ∈ s, ∫ ω, ∫ σ, F j σ ∂μ ω ∂amb := by
  have h1 : ∀ ω, ∫ σ, (∑ j ∈ s, F j σ) ∂μ ω = ∑ j ∈ s, ∫ σ, F j σ ∂μ ω :=
    fun ω => integral_finsetSum (f := F) s (fun j hj => hI j hj ω)
  simp only [h1]
  exact integral_finsetSum (f := fun j ω => ∫ σ, F j σ ∂μ ω) s hO

private theorem avg_dom {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Ω → Measure X) (amb : Measure Ω) (F G : X → ℝ)
    (hG : ∀ ω, Integrable G (μ ω)) (hGO : Integrable (fun ω => ∫ σ, G σ ∂μ ω) amb)
    (hFG : ∀ σ, |F σ| ≤ G σ) :
    |∫ ω, ∫ σ, F σ ∂μ ω ∂amb| ≤ ∫ ω, ∫ σ, G σ ∂μ ω ∂amb := by
  have hin : ∀ ω, ‖∫ σ, F σ ∂μ ω‖ ≤ ∫ σ, G σ ∂μ ω := fun ω =>
    norm_integral_le_of_norm_le (hG ω)
      (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hFG σ)
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hGO (ae_of_all _ hin)

private theorem avg_unit {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Ω → Measure X) (amb : Measure Ω) [IsProbabilityMeasure amb] (F : X → ℝ)
    (hμ : ∀ ω, IsProbabilityMeasure (μ ω)) (hF : ∀ σ, |F σ| ≤ 1) :
    |∫ ω, ∫ σ, F σ ∂μ ω ∂amb| ≤ 1 := by
  have hin : ∀ ω, |∫ σ, F σ ∂μ ω| ≤ 1 := by
    intro ω
    have := hμ ω
    have h := norm_integral_le_of_norm_le_const (μ := μ ω) (f := F) (C := 1)
      (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hF σ)
    rw [Real.norm_eq_abs] at h
    simpa using h
  have h := norm_integral_le_of_norm_le_const (μ := amb)
    (f := fun ω => ∫ σ, F σ ∂μ ω) (C := 1)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hin ω)
  rw [Real.norm_eq_abs] at h
  simpa using h

public theorem CRAlgebra : Parisi.CRAlgebraStatement := by
  intro p d L hint K i B
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ a F _
    unfold Parisi.crAvg Parisi.Spatial.markedAverage
    exact avg_smul (stageMeasure p K (Parisi.Spatial.amp d L i ∅) B)
      (Parisi.Spatial.ambient d L) a F
  · intro n F G hF hG
    have hFi := crInt_parts hint K i B n F hF
    have hGi := crInt_parts hint K i B n G hG
    unfold Parisi.crAvg Parisi.Spatial.markedAverage
    exact avg_add (stageMeasure p K (Parisi.Spatial.amp d L i ∅) B)
      (Parisi.Spatial.ambient d L) F G hFi.1 hGi.1 hFi.2 hGi.2
  · intro ι s _ F hF
    have hI : ∀ j ∈ s, ∀ ω, Integrable (F j) (stageMeasure p K (Parisi.Spatial.amp d L i ∅) B ω) :=
      fun j hj => (crInt_parts hint K i B _ (F j) (hF j hj)).1
    have hO : ∀ j ∈ s, Integrable
        (fun ω => ∫ σ, F j σ ∂stageMeasure p K (Parisi.Spatial.amp d L i ∅) B ω)
        (Parisi.Spatial.ambient d L) :=
      fun j hj => (crInt_parts hint K i B _ (F j) (hF j hj)).2
    unfold Parisi.crAvg Parisi.Spatial.markedAverage
    exact avg_sum (stageMeasure p K (Parisi.Spatial.amp d L i ∅) B)
      (Parisi.Spatial.ambient d L) s F hI hO
  · intro _ F G _ hG hFG
    have hGi := crInt_parts hint K i B _ G hG
    unfold Parisi.crAvg Parisi.Spatial.markedAverage
    exact avg_dom (stageMeasure p K (Parisi.Spatial.amp d L i ∅) B)
      (Parisi.Spatial.ambient d L) F G hGi.1 hGi.2 hFG
  · intro _ F _ hU
    unfold Parisi.crAvg Parisi.Spatial.markedAverage
    exact avg_unit (stageMeasure p K (Parisi.Spatial.amp d L i ∅) B)
      (Parisi.Spatial.ambient d L) F (fun ω => inferInstance) hU

end

end Parisi.ComparisonRecursion.Proofs
