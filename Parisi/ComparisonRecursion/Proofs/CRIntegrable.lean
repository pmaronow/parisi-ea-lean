module
public import Parisi.ComparisonRecursion.Statements.Expect

namespace Parisi.ComparisonRecursion.Proofs

open MeasureTheory Filter Set
open Parisi Parisi.Spatial

private theorem ambient_isProbabilityMeasure (d : Dim) (L : Side) :
    IsProbabilityMeasure (ambient d L) := by
  unfold ambient treeLaw Cascade.markedLaw
  infer_instance

private theorem replica_integrable {d : Dim} {L : Side} {F : Spatial.Test d L} {C : ℝ}
    (hm : Measurable F) (hC : ∀ σ, |F σ| ≤ C) (G : Law (Spin (Torus d L))) :
    Integrable F (replicas G).toMeasure := by
  refine Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs]
  exact hC σ

private theorem replica_integral_norm_le {d : Dim} {L : Side} {F : Spatial.Test d L} {C : ℝ}
    (hC : ∀ σ, |F σ| ≤ C) (G : Law (Spin (Torus d L))) :
    ‖∫ σ, F σ ∂(replicas G).toMeasure‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := (replicas G).toMeasure) (f := F) (C := C)
    (Eventually.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hC σ)
  rw [probReal_univ, mul_one] at h
  exact h

public theorem CRIntegrable : Parisi.CRIntegrableStatement := by
  intro hFac hIid p d L hA
  unfold Parisi.crIntegrable
  intro K i B n F hF
  dsimp only
  obtain ⟨-, hm, C, hC⟩ := hFac d L n F hF
  obtain ⟨-, -, -, -, -, hG, -, -⟩ := hA
  have hGm : Measurable ((auxSpin p K (amp d L i ∅)).conditionPlus B) :=
    (hG K (amp d L i ∅) B).1
  have hI : Measurable (fun G : Law (Spin (Torus d L)) =>
      ∫ σ, F σ ∂(replicas G).toMeasure) :=
    hIid hFac d L n F hF
  have hmeas := hI.comp hGm
  have : IsProbabilityMeasure (ambient d L) := ambient_isProbabilityMeasure d L
  refine ⟨fun ω => replica_integrable hm hC _, ?_⟩
  exact Integrable.of_bound hmeas.aestronglyMeasurable C
    (Eventually.of_forall fun ω => replica_integral_norm_le hC _)

end Parisi.ComparisonRecursion.Proofs
