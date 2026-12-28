module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open MeasureTheory

public theorem auxPathProjNormalize : Parisi.auxPathProjNormalizeStatement := by
  unfold Parisi.auxPathProjNormalizeStatement
  intro p d L hG hC hI hmean
  unfold Parisi.auxPathProjGauged at hG
  set μ := (Parisi.iid (Parisi.Spatial.Inputs d L)).toMeasure with hμ

  have hlog : ∀ z : Parisi.Spatial.Inputs d L → ℝ,
      Parisi.Spatial.pathLog p 1 z (Parisi.Local.allPlus (Parisi.Torus d L)) =
        (∑ i, z i ^ 2) / 2 -
          Parisi.Spatial.potential p 1 (Parisi.Local.allPlus (Parisi.Torus d L)) z := by
    intro z
    unfold Parisi.Spatial.potential
    ring
  have hquad : Continuous (fun z : Parisi.Spatial.Inputs d L → ℝ => (∑ i, z i ^ 2) / 2) := by
    fun_prop

  have hcontLog : Continuous (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Parisi.Spatial.pathLog p 1 z (Parisi.Local.allPlus (Parisi.Torus d L))) := by
    have hfun : (fun z : Parisi.Spatial.Inputs d L → ℝ =>
        Parisi.Spatial.pathLog p 1 z (Parisi.Local.allPlus (Parisi.Torus d L))) =
        fun z => (∑ i, z i ^ 2) / 2 -
          Parisi.Spatial.potential p 1 (Parisi.Local.allPlus (Parisi.Torus d L)) z :=
      funext hlog
    rw [hfun]
    exact hquad.sub hC.continuous

  have hint0 : Integrable (fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Real.exp (Parisi.Spatial.pathLog p 1 z (Parisi.Local.allPlus (Parisi.Torus d L)))) μ :=
    hI (Parisi.Local.allPlus (Parisi.Torus d L))

  have hconst : ∀ σ : Parisi.Spin (Parisi.Torus d L),
      ∫ z, Real.exp (Parisi.Spatial.pathLog p 1 z σ) ∂μ =
        ∫ z, Real.exp (Parisi.Spatial.pathLog p 1 z (Parisi.Local.allPlus (Parisi.Torus d L))) ∂μ := by
    intro σ
    obtain ⟨hpres, hgz⟩ := hG σ
    obtain ⟨hemb, hmp⟩ := hpres
    have key : ∫ z, Real.exp (Parisi.Spatial.pathLog p 1
          (Parisi.auxPathProjGauge σ z) (Parisi.Local.allPlus (Parisi.Torus d L))) ∂μ =
        ∫ w, Real.exp (Parisi.Spatial.pathLog p 1 w
          (Parisi.Local.allPlus (Parisi.Torus d L))) ∂μ :=
      hmp.integral_comp hemb (fun w => Real.exp (Parisi.Spatial.pathLog p 1 w
        (Parisi.Local.allPlus (Parisi.Torus d L))))
    calc ∫ z, Real.exp (Parisi.Spatial.pathLog p 1 z σ) ∂μ
        = ∫ z, Real.exp (Parisi.Spatial.pathLog p 1
            (Parisi.auxPathProjGauge σ z) (Parisi.Local.allPlus (Parisi.Torus d L))) ∂μ := by
          congr 1
          funext z
          rw [hgz z]
      _ = _ := key

  have hmean' : ∫ z, ∑ σ, Real.exp (Parisi.Spatial.pathLog p 1 z σ) ∂μ = 1 := by
    have h := hmean
    unfold Parisi.Spatial.pathMean at h
    simpa only [mul_one] using h
  have hsplit : ∫ z, ∑ σ, Real.exp (Parisi.Spatial.pathLog p 1 z σ) ∂μ =
      ∑ σ, ∫ z, Real.exp (Parisi.Spatial.pathLog p 1 z σ) ∂μ :=
    integral_finsetSum _ (fun σ _ => hI σ)
  have hcard : ∑ σ : Parisi.Spin (Parisi.Torus d L), ∫ z, Real.exp (Parisi.Spatial.pathLog p 1 z σ) ∂μ =
      (Fintype.card (Parisi.Spin (Parisi.Torus d L)) : ℝ) *
        ∫ z, Real.exp (Parisi.Spatial.pathLog p 1 z (Parisi.Local.allPlus (Parisi.Torus d L))) ∂μ := by
    rw [Finset.sum_congr rfl (fun σ _ => hconst σ), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hI0 : (Fintype.card (Parisi.Spin (Parisi.Torus d L)) : ℝ) *
      ∫ z, Real.exp (Parisi.Spatial.pathLog p 1 z (Parisi.Local.allPlus (Parisi.Torus d L))) ∂μ = 1 := by
    rw [← hcard, ← hsplit]
    exact hmean'
  refine ⟨?_, ?_, ?_⟩
  · unfold Parisi.auxPathProjWeight
    exact continuous_const.mul (Real.continuous_exp.comp hcontLog)
  · unfold Parisi.auxPathProjWeight
    exact hint0.const_mul _
  · unfold Parisi.auxPathProjWeight
    rw [integral_const_mul]
    exact hI0

end Parisi.AuxPath.Proofs
