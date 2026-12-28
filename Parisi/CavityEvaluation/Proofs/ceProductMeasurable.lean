module
public import Parisi.CavityEvaluation.Statements.Transfer

namespace Parisi.CavityEvaluation.Proofs

open MeasureTheory

private theorem measurable_sampleAt_val (n : ℕ) :
    Measurable (fun σ : ℕ → ℝ => Parisi.sampleAt σ (fun i : Fin n => i.val)) := by
  unfold Parisi.sampleAt
  exact measurable_pi_iff.2 (fun i => measurable_pi_apply _)

private theorem ceProduct_eq_map (n : ℕ)
    (hpi : ∀ G : Parisi.Law ℝ,
      ((Parisi.replicas G).map
        (fun σ : ℕ → ℝ => Parisi.sampleAt σ (fun i : Fin n => i.val))).toMeasure =
        Measure.pi (fun _ : Fin n => G.toMeasure))
    (G : Parisi.Law ℝ) :
    Parisi.ceProduct n G =
      Measure.map (fun σ : ℕ → ℝ => Parisi.sampleAt σ (fun i : Fin n => i.val))
        (Parisi.replicas G).toMeasure := by
  have h := hpi G
  rw [ProbabilityMeasure.toMeasure_map] at h
  exact h.symm

public theorem ceProductMeasurable : Parisi.ceProductMeasurableStatement := by
  unfold Parisi.ceProductMeasurableStatement
  intro hR n
  unfold Parisi.Contracts.ReplicasStatement at hR
  have hA := hR.1 ℝ
  have hpi : ∀ G : Parisi.Law ℝ,
      ((Parisi.replicas G).map
        (fun σ : ℕ → ℝ => Parisi.sampleAt σ (fun i : Fin n => i.val))).toMeasure =
        Measure.pi (fun _ : Fin n => G.toMeasure) :=
    fun G => hA.2 G n (fun i : Fin n => i.val) (fun a b h => Fin.ext h)
  have hmeas : Measurable (fun G : Parisi.Law ℝ => (Parisi.replicas G).toMeasure) :=
    measurable_subtype_coe.comp hA.1
  have hkern : Parisi.ceProduct n = fun G : Parisi.Law ℝ =>
      Measure.map (fun σ : ℕ → ℝ => Parisi.sampleAt σ (fun i : Fin n => i.val))
        (Parisi.replicas G).toMeasure :=
    funext (ceProduct_eq_map n hpi)
  rw [hkern]
  exact (Measure.measurable_map _ (measurable_sampleAt_val n)).comp hmeas

end Parisi.CavityEvaluation.Proofs
