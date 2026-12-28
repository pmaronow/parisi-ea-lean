module
public import Parisi.FiniteRecursion.Statements.Scalar

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory

private lemma smooth_zero_var (m : ℝ) (f : ℝ → ℝ) (h : ℝ) :
    Parisi.smooth m 0 f h = f h := by
  have hsq : Real.sqrt 0 = 0 := Real.sqrt_zero
  unfold Parisi.smooth
  split_ifs with hm
  · simp [hsq, Parisi.standard]
  · simp only [hsq, zero_mul, add_zero]
    have hc : ∀ c : ℝ, ∫ _z, c ∂Parisi.standard = c := fun c => by
      simp [Parisi.standard]
    rw [hc, Real.log_exp]
    exact mul_div_cancel_left₀ (f h) hm

public theorem ScalarCell : Parisi.FiniteRecursion.ScalarCellStatement := by
  unfold Parisi.FiniteRecursion.ScalarCellStatement
  intro hSupp hStep p ν hfin l u m hl hlu hu hc
  funext h
  rcases eq_or_lt_of_le hlu with heq | hlt
  ·
    rw [← heq, sub_self, mul_zero, smooth_zero_var]
  ·
    have hβ : Real.sqrt p.t ≠ 0 := (Real.sqrt_pos.mpr p.ht).ne'
    have hcdf : ∀ s ∈ Set.Ico l u, Paper.parisiCDF ν s = m := fun s hs =>
      (show Paper.parisiCDF ν s = Parisi.FiniteRecursion.cumulative ν s from rfl).trans (hc s hs)
    have hdonor := FRSB.parisiPotential_coleHopf_of_finite_support (Real.sqrt p.t) hβ ν
      (hSupp ν hfin) hl hlt hu hcdf h
    have hs : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hl hlu, hu⟩
    have hv : 0 ≤ p.t * (u - l) := mul_nonneg p.ht.le (sub_nonneg.mpr hlu)
    have hstep := hStep p ν u hs m (p.t * (u - l)) hv h
    have hsq : Real.sqrt p.t ^ 2 = p.t := Real.sq_sqrt p.ht.le
    rw [hstep]
    unfold Parisi.FiniteRecursion.value
    rw [hdonor, hsq]

end Parisi.FiniteRecursion.Proofs
