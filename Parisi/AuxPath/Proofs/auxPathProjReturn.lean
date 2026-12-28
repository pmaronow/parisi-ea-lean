module
public import Parisi.AuxPath.Statements.Project

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial Parisi.Local

variable {d : Dim} {L : Side}

private lemma increment_gauge (σ : Spin (Torus d L)) (k : ℕ) (z : Inputs d L → ℝ)
    (x : Torus d L) :
    Spatial.increment (pathPart (auxPathProjGauge σ z)) k x =
      Parisi.sign (σ x) * Spatial.increment (pathPart z) k x := by
  simp only [Spatial.increment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val + 1 = k
  · simp [h, pathPart, auxPathProjGauge, Spatial.signedVec]
  · simp [h]

private lemma projectedDifference_gauge (σ : Spin (Torus d L)) (k : ℕ) (z : Inputs d L → ℝ) :
    Spatial.projectedDifference k (auxPathProjGauge σ z) (Local.allPlus _) =
      Spatial.projectedDifference k z σ := by
  unfold Spatial.projectedDifference
  congr 1
  funext x
  have h1 : Parisi.sign (Local.allPlus (Torus d L) x) = 1 := by
    simp [Local.allPlus, Parisi.sign]
  simp only [Spatial.signedVec, Pi.sub_apply, increment_gauge, h1]
  ring

private def tiltAt (p : Parameters) (k : ℕ) (y : Inputs d L → ℝ) : ℝ :=
  auxPathProjWeight p y * sizeSq (Spatial.projectedDifference k y (Local.allPlus _)) /
    (Fintype.card (Spin (Torus d L)) : ℝ)

private lemma summand_fun (p : Parameters) (σ : Spin (Torus d L))
    (hlog : ∀ z, pathLog p 1 (auxPathProjGauge σ z) (Local.allPlus _) = pathLog p 1 z σ)
    (k : ℕ) :
    (fun z : Inputs d L → ℝ =>
        Real.exp (pathLog p 1 z σ) * sizeSq (Spatial.projectedDifference k z σ)) =
      fun z => tiltAt p k (auxPathProjGauge σ z) := by
  funext z
  have hM : (Fintype.card (Spin (Torus d L)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold tiltAt auxPathProjWeight
  rw [projectedDifference_gauge, hlog, eq_div_iff hM]
  ring

public theorem auxPathProjReturn : Parisi.auxPathProjReturnStatement := by
  intro p d L Q hG hW k hint
  obtain ⟨hWint, hWeq⟩ := hW _ hint
  have hWeq' : ∫ z, auxPathProjWeight p z *
        sizeSq (Spatial.projectedDifference k z (Local.allPlus _))
        ∂(iid (Inputs d L)).toMeasure =
      ∫ z, sizeSq (Spatial.projectedDifference k z (Local.allPlus _)) ∂Q.toMeasure := hWeq
  have hM : (0 : ℝ) < (Fintype.card (Spin (Torus d L)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hTilt : Integrable (tiltAt p k) (iid (Inputs d L)).toMeasure := by
    unfold tiltAt
    exact hWint.div_const _

  have hpre : ∀ σ : Spin (Torus d L),
      MeasurableEmbedding (auxPathProjGauge σ) ∧
        MeasurePreserving (auxPathProjGauge σ) (iid (Inputs d L)).toMeasure
          (iid (Inputs d L)).toMeasure := fun σ => (hG σ).1
  have hterm : ∀ σ : Spin (Torus d L),
      Integrable (fun z : Inputs d L → ℝ =>
        Real.exp (pathLog p 1 z σ) * sizeSq (Spatial.projectedDifference k z σ))
        (iid (Inputs d L)).toMeasure := by
    intro σ
    rw [summand_fun p σ (fun z => (hG σ).2 z) k]
    exact (hpre σ).2.integrable_comp_of_integrable hTilt
  have hspin : ∀ σ : Spin (Torus d L),
      ∫ z, Real.exp (pathLog p 1 z σ) * sizeSq (Spatial.projectedDifference k z σ)
        ∂(iid (Inputs d L)).toMeasure =
      (∫ z, sizeSq (Spatial.projectedDifference k z (Local.allPlus _)) ∂Q.toMeasure) /
        (Fintype.card (Spin (Torus d L)) : ℝ) := by
    intro σ
    have hdiv : ∫ y, tiltAt p k y ∂(iid (Inputs d L)).toMeasure =
        (∫ z, sizeSq (Spatial.projectedDifference k z (Local.allPlus _)) ∂Q.toMeasure) /
          (Fintype.card (Spin (Torus d L)) : ℝ) := by
      rw [← hWeq']
      unfold tiltAt
      exact integral_div _ _
    rw [summand_fun p σ (fun z => (hG σ).2 z) k]
    calc ∫ z, tiltAt p k (auxPathProjGauge σ z) ∂(iid (Inputs d L)).toMeasure
        = ∫ y, tiltAt p k y ∂(iid (Inputs d L)).toMeasure :=
          (hpre σ).2.integral_comp (hpre σ).1 (tiltAt p k)
      _ = _ := hdiv
  show ∫ z, ∑ σ, Real.exp (pathLog p 1 z σ) *
      sizeSq (Spatial.projectedDifference k z σ) ∂(iid (Inputs d L)).toMeasure = _
  rw [integral_finsetSum Finset.univ (fun σ _ => hterm σ)]
  simp only [hspin]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end Parisi.AuxPath.Proofs
