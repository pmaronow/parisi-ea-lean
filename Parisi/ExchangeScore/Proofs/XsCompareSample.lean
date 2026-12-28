module
public import Parisi.ExchangeScore.Statements.Orders

namespace Parisi.ExchangeScore.Proofs

open MeasureTheory

private theorem abs_integral_le_const_mul_integral {X : Type} [MeasurableSpace X]
    (μ : Measure X) {F H : X → ℝ} {C : ℝ} (hF : Integrable F μ) (hH : Integrable H μ)
    (hFH : ∀ x, |F x| ≤ C * H x) :
    |∫ x, F x ∂μ| ≤ C * ∫ x, H x ∂μ := by
  calc |∫ x, F x ∂μ| ≤ ∫ x, |F x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, C * H x ∂μ := integral_mono hF.abs (hH.const_mul C) hFH
    _ = C * ∫ x, H x ∂μ := integral_const_mul C _

public theorem XsCompareSample : Parisi.XsCompareSampleStatement := by
  unfold Parisi.XsCompareSampleStatement
  intro d L p K i B F G hFn hGn hFok hGok C _hC hFG
  unfold Parisi.xsNice at hFn hGn
  unfold Parisi.xsSampleOK at hFok hGok
  obtain ⟨-, -, hFint⟩ := hFn
  obtain ⟨-, -, hGint⟩ := hGn
  obtain ⟨-, hFamb, -⟩ := hFok
  obtain ⟨-, hGamb, -⟩ := hGok

  have hpt : ∀ ω,
      |Parisi.xsSample p K i B F ω| ≤ C * Parisi.xsSample p K i B G ω := by
    intro ω
    unfold Parisi.xsSample Parisi.xsMean
    exact abs_integral_le_const_mul_integral _ (hFint _) (hGint _) hFG

  show |∫ ω, Parisi.xsSample p K i B F ω ∂(Parisi.Spatial.ambient d L)| ≤
    C * ∫ ω, Parisi.xsSample p K i B G ω ∂(Parisi.Spatial.ambient d L)
  calc |∫ ω, Parisi.xsSample p K i B F ω ∂(Parisi.Spatial.ambient d L)|
      ≤ ∫ ω, |Parisi.xsSample p K i B F ω| ∂(Parisi.Spatial.ambient d L) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, C * Parisi.xsSample p K i B G ω ∂(Parisi.Spatial.ambient d L) :=
        integral_mono hFamb.abs (hGamb.const_mul C) hpt
    _ = C * ∫ ω, Parisi.xsSample p K i B G ω ∂(Parisi.Spatial.ambient d L) :=
        integral_const_mul C _

end Parisi.ExchangeScore.Proofs
