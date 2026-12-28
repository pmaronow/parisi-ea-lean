module
public import Parisi.CavityApproximation.Statements.Shape

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private theorem caMeanUpper_avg_le {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ) (b : ℝ)
    (hc : ∀ i, c i ≤ b) : (∑ i, c i) / (n : ℝ) ≤ b := by
  have hsum : ∑ i, c i ≤ ∑ _i : Fin n, b := Finset.sum_le_sum (fun i _ => hc i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ hnpos]
  linarith [hsum]

public theorem caMeanUpper : Parisi.caMeanUpperStatement := by
  unfold Parisi.caMeanUpperStatement
  intro hAvg hRatio n hn μ v hv h
  unfold Parisi.caRatioMeanStatement at hRatio
  unfold Parisi.caAvgIntegralStatement at hAvg
  have hi : ∀ i : Fin n, Integrable (fun y : Parisi.CaVec n => Parisi.caU h (y i)) μ :=
    fun i => (hRatio n μ v hv h i).1
  have hint : ∀ i : Fin n, (∫ y, Parisi.caU h (y i) ∂μ) ≤ Real.exp (v / 2) :=
    fun i => (hRatio n μ v hv h i).2
  obtain ⟨hIntAvg, hEqAvg⟩ :=
    hAvg (Parisi.CaVec n) μ n (fun i y => Parisi.caU h (y i)) hi
  refine ⟨hIntAvg, ?_⟩
  have hM : (∫ y, Parisi.caM h y ∂μ) =
      Parisi.caAvg (fun i => ∫ y, Parisi.caU h (y i) ∂μ) := hEqAvg
  rw [hM]
  exact caMeanUpper_avg_le hn (fun i => ∫ y, Parisi.caU h (y i) ∂μ) (Real.exp (v / 2)) hint

end Parisi.CavityApproximation.Proofs
