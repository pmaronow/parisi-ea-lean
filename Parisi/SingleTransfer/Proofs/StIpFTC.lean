module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Set

private theorem ftc_pointwise {Ω : Type} (M D : ℝ → Ω → ℝ) (e : Ω)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => M u e) (D s e) s)
    (hi : Integrable (fun s => D s e) Parisi.ST.Ip.unitTime) :
    M 1 e - M 0 e = ∫ s, D s e ∂Parisi.ST.Ip.unitTime := by
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le hle
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u => M u e) (D x e) x := by
    rw [hu]
    exact hd
  have hint : IntervalIntegrable (fun s => D s e) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2 hi
  have key : ∫ y in (0 : ℝ)..1, D y e = M 1 e - M 0 e :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le hle] at key
  exact key.symm

public theorem StIpFTC : Parisi.StIpFTCStatement := by
  intro Ω _ ν _ M D h0 h1 hae hint
  have hS : SFinite Parisi.ST.Ip.unitTime := by
    unfold Parisi.ST.Ip.unitTime
    infer_instance

  have hslice : ∀ᵐ e ∂ν, Integrable (fun s => D s e) Parisi.ST.Ip.unitTime :=
    hint.prod_left_ae

  have hpt : ∀ᵐ e ∂ν, M 1 e - M 0 e = ∫ s, D s e ∂Parisi.ST.Ip.unitTime := by
    filter_upwards [hae, hslice] with e hd hi
    exact ftc_pointwise M D e hd hi

  have hGint : Integrable (fun e => ∫ s, D s e ∂Parisi.ST.Ip.unitTime) ν :=
    hint.integral_prod_right

  have hAbsInt : Integrable (fun e => ∫ s, |D s e| ∂Parisi.ST.Ip.unitTime) ν := by
    have h : Integrable (fun e => ∫ s, ‖D s e‖ ∂Parisi.ST.Ip.unitTime) ν :=
      hint.integral_norm_prod_right
    simpa only [Real.norm_eq_abs] using h

  have hLeft : (∫ e, M 1 e ∂ν) - (∫ e, M 0 e ∂ν) =
      ∫ e, (∫ s, D s e ∂Parisi.ST.Ip.unitTime) ∂ν := by
    rw [← integral_sub h1 h0]
    apply integral_congr_ae
    filter_upwards [hpt] with e he
    exact he

  have hAbs : |∫ e, (∫ s, D s e ∂Parisi.ST.Ip.unitTime) ∂ν| ≤
      ∫ e, |∫ s, D s e ∂Parisi.ST.Ip.unitTime| ∂ν :=
    abs_integral_le_integral_abs
  have hpoint : ∀ e, |∫ s, D s e ∂Parisi.ST.Ip.unitTime| ≤
      ∫ s, |D s e| ∂Parisi.ST.Ip.unitTime :=
    fun e => abs_integral_le_integral_abs
  have hMono : ∫ e, |∫ s, D s e ∂Parisi.ST.Ip.unitTime| ∂ν ≤
      ∫ e, ∫ s, |D s e| ∂Parisi.ST.Ip.unitTime ∂ν :=
    integral_mono hGint.abs hAbsInt hpoint

  have hI : Integrable (Function.uncurry fun s e => |D s e|)
      (Parisi.ST.Ip.unitTime.prod ν) := hint.norm
  have hSwap : ∫ e, (∫ s, |D s e| ∂Parisi.ST.Ip.unitTime) ∂ν =
      ∫ s, (∫ e, |D s e| ∂ν) ∂Parisi.ST.Ip.unitTime :=
    (integral_integral_swap hI).symm
  rw [hLeft]
  exact hAbs.trans (hMono.trans_eq hSwap)

end Parisi.SingleTransfer.Proofs
