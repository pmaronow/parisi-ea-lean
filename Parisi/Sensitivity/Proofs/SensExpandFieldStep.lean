module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

open MeasureTheory

private theorem oddField_eq_avg_siteSum (hPoint : Parisi.SensExpandPointStatement)
    (hFinite : Parisi.SensFiniteLawStatement) (hKernel : Parisi.Contracts.SpinKernelStatement)
    (p : Parisi.Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Parisi.Profile V) (ψ : ℝ → ℝ) (hψ : Parisi.SensOdd ψ) :
    Parisi.Local.oddField p K ψ =
      (∫ z, ∑ i, Parisi.sensSiteTerm p K ψ i z ∂(Parisi.iid (Parisi.Features V)).toMeasure) /
        (Fintype.card V : ℝ) := by
  unfold Parisi.Local.oddField
  rw [integral_congr_ae (ae_of_all _ fun z => (hPoint hFinite hKernel p V K ψ hψ z).1)]
  simp only [Parisi.mean, integral_div]

private theorem integral_siteSum (hSite : Parisi.SensSiteIntegrableStatement)
    (p : Parisi.Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Parisi.Profile V) (ψ : ℝ → ℝ) (hψ : Parisi.SensOdd ψ) :
    (∫ z, ∑ i, Parisi.sensSiteTerm p K ψ i z ∂Parisi.sensNoise V) =
      ∑ i, ∫ z, Parisi.sensSiteTerm p K ψ i z ∂Parisi.sensNoise V :=
  integral_finsetSum Finset.univ fun i _ => hSite p V K ψ hψ i

private theorem sensObs_eq_siteSum (hPoint : Parisi.SensExpandPointStatement)
    (hFinite : Parisi.SensFiniteLawStatement) (hKernel : Parisi.Contracts.SpinKernelStatement)
    (p : Parisi.Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Parisi.Profile V) (ψ : ℝ → ℝ) (hψ : Parisi.SensOdd ψ) :
    Parisi.sensObs (Parisi.amplitudes p K) (Parisi.sensFieldFun p ψ) =
      ∫ z, ∑ i, Parisi.sensSiteTerm p K ψ i z ∂Parisi.sensNoise V := by
  unfold Parisi.sensObs
  exact integral_congr_ae (ae_of_all _ fun z => (hPoint hFinite hKernel p V K ψ hψ z).2)

public theorem SensExpandFieldStep : Parisi.SensExpandFieldStepStatement := by
  intro hPoint hFinite hKernel hSite
  unfold Parisi.SensExpandFieldStatement
  intro p V _ _ _ K ψ hψ
  refine ⟨?_, ?_⟩
  · rw [oddField_eq_avg_siteSum hPoint hFinite hKernel p V K ψ hψ, integral_siteSum hSite p V K ψ hψ]
    simp only [Parisi.mean]
  · rw [oddField_eq_avg_siteSum hPoint hFinite hKernel p V K ψ hψ,
      sensObs_eq_siteSum hPoint hFinite hKernel p V K ψ hψ]

end Parisi.Sensitivity.Proofs
