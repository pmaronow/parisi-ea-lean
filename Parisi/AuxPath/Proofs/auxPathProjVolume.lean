module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open MeasureTheory
open Parisi.Spatial Parisi.Local

private lemma auxPathProjVolume_real (C M s P : ℝ) :
    C * Real.exp (-s / 2) * (M * Real.exp P) =
      Real.exp (-(s / 2 - P)) / (C * M)⁻¹ := by
  have h : -(s / 2 - P) = -s / 2 + P := by ring
  rw [h, Real.exp_add, div_inv_eq_mul]
  ring

private lemma auxPathProjVolume_card_pos (d : Dim) (L : Side) :
    (0 : ℝ) < (Fintype.card (Spin (Torus d L)) : ℝ) := by
  have h : 0 < Fintype.card (Spin (Torus d L)) :=
    Fintype.card_pos_iff.mpr ⟨allPlus _⟩
  exact_mod_cast h

public theorem auxPathProjVolume : Parisi.auxPathProjVolumeStatement := by
  unfold Parisi.auxPathProjVolumeStatement
  intro p d L Q hcont hQ C hC hI
  have hM := auxPathProjVolume_card_pos d L
  have hf : Measurable (fun z : Inputs d L → ℝ =>
      ENNReal.ofReal (C * Real.exp (-(sqNorm z) / 2))) := by
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    unfold sqNorm
    fun_prop
  have hg : Measurable (fun z : Inputs d L → ℝ =>
      ENNReal.ofReal (Parisi.auxPathProjWeight (d := d) (L := L) p z)) :=
    hcont.measurable.ennreal_ofReal
  unfold densityOn
  refine ⟨(C * (Fintype.card (Spin (Torus d L)) : ℝ))⁻¹, inv_pos.mpr (mul_pos hC hM), ?_⟩
  rw [Measure.restrict_univ, hQ, hI, ← MeasureTheory.withDensity_mul _ hf hg]
  congr 1
  funext z
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.exp_pos (-(sqNorm z) / 2)).le)]
  congr 1
  unfold Parisi.auxPathProjWeight Parisi.Spatial.potential sqNorm
  exact auxPathProjVolume_real C _ _ _

end Parisi.AuxPath.Proofs
