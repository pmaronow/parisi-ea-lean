module
public import Parisi.SingleTransfer.Statements.Variance

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

public theorem StCenter : Parisi.StCenterStatement := by
  intro p d L s P hT G A hG hmeas hsq hvar
  unfold Parisi.ST.Transfers at hT
  unfold Parisi.ST.Spread
  have hL2 : MemLp (Parisi.ST.plusEval G) 2 P.toMeasure :=
    (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hsq
  have hL1 : Integrable (Parisi.ST.plusEval G) P.toMeasure :=
    hL2.integrable (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∫ z, Parisi.ST.plusEval G z ∂P.toMeasure := ⟨_, rfl⟩
  have h2 : Integrable (fun z => Parisi.ST.plusEval G z ^ 2 - (2 * m) * Parisi.ST.plusEval G z)
      P.toMeasure := hsq.sub (hL1.const_mul (2 * m))
  have hgauge : Parisi.ST.GaugeJoint (fun z σ => (G z σ - m) ^ 2) := by
    intro τ z σ
    show (G _ _ - m) ^ 2 = (G z σ - m) ^ 2
    rw [hG τ z σ]
  have hint : Integrable (fun z => (Parisi.ST.plusEval G z - m) ^ 2) P.toMeasure :=
    (h2.add (integrable_const (m ^ 2))).congr
      (ae_of_all _ fun z => by simp only [Pi.add_apply]; ring)
  obtain ⟨hpint, hmean⟩ := hT _ hgauge hint
  refine ⟨m, hpint, ?_⟩
  rw [hmean]
  have hcalc : ∫ z, (Parisi.ST.plusEval G z - m) ^ 2 ∂P.toMeasure =
      Parisi.varOf P (Parisi.ST.plusEval G) := by
    have e1 : ∫ z, (Parisi.ST.plusEval G z - m) ^ 2 ∂P.toMeasure =
        ∫ z, (Parisi.ST.plusEval G z ^ 2 - (2 * m) * Parisi.ST.plusEval G z + m ^ 2)
          ∂P.toMeasure :=
      integral_congr_ae (ae_of_all _ fun z => by ring)
    rw [e1, integral_add h2 (integrable_const _), integral_sub hsq (hL1.const_mul (2 * m)),
      integral_const_mul, integral_const]
    simp only [Parisi.varOf, smul_eq_mul, probReal_univ, ← hm]
    ring
  exact hcalc.le.trans hvar

end Parisi.SingleTransfer.Proofs
