module
public import Parisi.Gauge.Statements.Density

namespace Parisi.Gauge.Proofs

open MeasureTheory
open scoped ENNReal

private theorem scaleDensity_aux {X : Type} [MeasureSpace X] (P : Parisi.Law X)
    (m : ℝ) (U : X → ℝ) (hm : 0 < m)
    (h : ENNReal.ofReal m • P.toMeasure =
      volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-U z)))) :
    P.toMeasure = (volume.restrict Set.univ).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-U x) / m)) := by
  have hr0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hrtop : ENNReal.ofReal m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdens : (fun x => ENNReal.ofReal (Real.exp (-U x) / m)) =
      (ENNReal.ofReal m)⁻¹ • (fun z => ENNReal.ofReal (Real.exp (-U z))) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_div_of_pos hm, div_eq_mul_inv]
    exact mul_comm _ _
  rw [Measure.restrict_univ, hdens,
    withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr hr0), ← h, smul_smul,
    ENNReal.inv_mul_cancel hr0 hrtop, one_smul]

public theorem GaugeScaleDensity : Parisi.GaugeScaleDensityStatement := by
  intro X _ P m U hm h
  unfold Parisi.Local.densityOn
  exact ⟨m, hm, scaleDensity_aux P m U hm h⟩

end Parisi.Gauge.Proofs
