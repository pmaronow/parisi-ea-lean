module
public import Parisi.SingleTransfer.Statements.Orbit

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Parisi.ST

variable {d : Dim} {L : Side}

private theorem integrable_of_noisyBound {b : W d L → ℝ} (hb : NoisyBound b) :
    Integrable b (μ d L) := by
  have : IsFiniteMeasure (μ d L) := by
    unfold μ
    infer_instance
  obtain ⟨B, hB⟩ := hb.2.1
  exact Integrable.of_bound hb.1.aestronglyMeasurable B
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hB w)

private theorem integral_translate {b : W d L → ℝ} (a : Torus d L)
    (hP : Preserves (shiftW a)) :
    ∫ w, b (shiftW a w) ∂μ d L = ∫ w, b w ∂μ d L :=
  hP.1.integral_comp hP.2 b

private theorem integrable_translate {b : W d L → ℝ} (a : Torus d L)
    (hP : Preserves (shiftW a)) (hb : NoisyBound b) :
    Integrable (fun w => b (shiftW a w)) (μ d L) :=
  (hP.1.integrable_comp_emb hP.2).mpr (integrable_of_noisyBound hb)

public theorem StTotalIntegral : Parisi.StTotalIntegralStatement := by
  unfold Parisi.StTotalIntegralStatement
  intro d L Z b hP hb
  have hconst : ∀ a : Torus d L, ∫ w, b (shiftW a w) ∂μ d L = ∫ w, b w ∂μ d L :=
    fun a => integral_translate a (hP a)
  unfold Parisi.ST.totalB Parisi.ST.sumBound Parisi.ST.nSites
  rw [integral_const_mul]
  rw [integral_finsetSum Finset.univ (fun a _ => integrable_translate a (hP a) hb)]
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Parisi.SingleTransfer.Proofs
