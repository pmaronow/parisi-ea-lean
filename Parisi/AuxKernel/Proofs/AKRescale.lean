module
public import Parisi.AuxKernel.Statements.Moments

namespace Parisi.AuxKernel.Proofs

open MeasureTheory

public theorem AKRescale : Parisi.AKRescaleStatement := by
  intro X instX μ Z Y m q C hm hZ hY hZmom
  unfold Parisi.AKBoundedMoment at hZmom ⊢
  obtain ⟨hint, hle⟩ := hZmom
  have hpow : ∀ᵐ z ∂μ, Real.rpow (Y z) q = Real.rpow m q * Real.rpow (Z z) q := by
    filter_upwards [hY, hZ] with z hyz hzpos
    rw [hyz]
    exact Real.mul_rpow hm.le hzpos.le
  have hcongr : ∫ z, Real.rpow (Y z) q ∂μ = ∫ z, Real.rpow m q * Real.rpow (Z z) q ∂μ :=
    integral_congr_ae hpow
  refine ⟨(hint.const_mul (Real.rpow m q)).congr (hpow.mono fun z hz => hz.symm), ?_⟩
  rw [hcongr, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hm.le q)

end Parisi.AuxKernel.Proofs
