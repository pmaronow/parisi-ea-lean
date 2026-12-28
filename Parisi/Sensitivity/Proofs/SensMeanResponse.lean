module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

open MeasureTheory Parisi Parisi.Local

private theorem barI_deriv_eq_mean {V : Type} [Fintype V] [DecidableEq V]
    (hResp : SensResponseStatement) (p : Parameters) (K : Profile V)
    (hK : ValidProfile K) (h : ℝ) :
    deriv (barI p K) h = mean (fun i => sensResponse p K i h) := by
  have hd : HasDerivAt (fun y => ∑ i, siteI p K i y) (∑ i, sensResponse p K i h) h :=
    HasDerivAt.fun_sum (fun i _ => hResp p V K hK i h)
  have hb : HasDerivAt (fun y => (∑ i, siteI p K i y) / (Fintype.card V : ℝ))
      ((∑ i, sensResponse p K i h) / (Fintype.card V : ℝ)) h :=
    hd.div_const _
  have hfun : barI p K = fun y => (∑ i, siteI p K i y) / (Fintype.card V : ℝ) := rfl
  have hderiv : deriv (barI p K) h = (∑ i, sensResponse p K i h) / (Fintype.card V : ℝ) := by
    rw [hfun]
    exact hb.deriv
  exact hderiv

private theorem test_mul_deriv_eq {V : Type} [Fintype V] [DecidableEq V]
    (hResp : SensResponseStatement) (p : Parameters) (K : Profile V)
    (hK : ValidProfile K) (ψ : ℝ → ℝ) :
    (fun h => ψ h * deriv (barI p K) h) =
      fun h => (∑ i, ψ h * sensResponse p K i h) / (Fintype.card V : ℝ) := by
  funext h
  rw [barI_deriv_eq_mean hResp p K hK h]
  simp only [mean, mul_div_assoc', Finset.mul_sum]

public theorem SensMeanResponse : Parisi.SensMeanResponseStatement := by
  intro hResp hInt p V _ _ _ K hK ψ hψ
  have hF := test_mul_deriv_eq hResp p K hK ψ
  simp only [atField]
  rw [hF, MeasureTheory.integral_div, MeasureTheory.integral_finsetSum]
  · simp only [mean]
  · intro i _
    exact hInt p V K ψ hψ i

end Parisi.Sensitivity.Proofs
