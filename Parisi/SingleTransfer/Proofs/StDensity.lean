module
public import Parisi.SingleTransfer.Statements.Variance

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private lemma key_identity (c N S P : ℝ) :
    c * Real.exp (-S / 2) * (N * Real.exp P) = Real.exp (-(S / 2 - P)) / (c * N)⁻¹ := by
  rw [div_inv_eq_mul, show -(S / 2 - P) = P + -S / 2 by ring, Real.exp_add]
  ring

public theorem StDensity : Parisi.StDensityStatement := by
  unfold Parisi.StDensityStatement
  intro p d L s P hP hC hG
  obtain ⟨c, hc, hiid⟩ := hG

  have hN : (0 : ℝ) < (Fintype.card (Parisi.ST.X d L) : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (Parisi.ST.X d L)) with h0 | hpos
    · exfalso
      have hz : P.toMeasure = 0 := by
        rw [hP]
        ext s' hs'
        simp [Parisi.ST.plusMeasure, Parisi.ST.plusMass, h0]
      have h1 : P.toMeasure Set.univ = 1 := measure_univ
      rw [hz] at h1
      simp at h1
    · exact_mod_cast hpos

  have hpl : Continuous fun z : Parisi.Spatial.Inputs d L → ℝ =>
      Parisi.Spatial.pathLog p s z (Parisi.Local.allPlus (Parisi.Torus d L)) := by
    have hEq : (fun z : Parisi.Spatial.Inputs d L → ℝ =>
        Parisi.Spatial.pathLog p s z (Parisi.Local.allPlus (Parisi.Torus d L))) =
        fun z => (∑ i, z i ^ 2) / 2 -
          Parisi.Spatial.potential p s (Parisi.Local.allPlus (Parisi.Torus d L)) z := by
      funext z
      unfold Parisi.Spatial.potential
      ring
    rw [hEq]
    exact (by fun_prop : Continuous fun z : Parisi.Spatial.Inputs d L → ℝ =>
      (∑ i, z i ^ 2) / 2).sub hC.continuous
  have hgm : Measurable fun z : Parisi.Spatial.Inputs d L → ℝ =>
      ENNReal.ofReal (c * Real.exp (-(∑ i, z i ^ 2) / 2)) := by
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    fun_prop
  have hhm : Measurable fun z : Parisi.Spatial.Inputs d L → ℝ =>
      ENNReal.ofReal (Parisi.ST.plusMass p d L s z) := by
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    unfold Parisi.ST.plusMass
    fun_prop
  unfold Parisi.Local.densityOn
  refine ⟨(c * (Fintype.card (Parisi.ST.X d L) : ℝ))⁻¹, inv_pos.mpr (mul_pos hc hN), ?_⟩
  rw [hP, Parisi.ST.plusMeasure, hiid, Measure.restrict_univ, ← withDensity_mul _ hgm hhm]
  congr 1
  funext z
  dsimp only [Pi.mul_apply]
  unfold Parisi.ST.plusMass
  have hnn : (0 : ℝ) ≤ c * Real.exp (-(∑ i, z i ^ 2) / 2) :=
    (mul_pos hc (Real.exp_pos _)).le
  rw [← ENNReal.ofReal_mul hnn]
  congr 1
  unfold Parisi.Spatial.potential
  exact key_identity _ _ _ _

end Parisi.SingleTransfer.Proofs
