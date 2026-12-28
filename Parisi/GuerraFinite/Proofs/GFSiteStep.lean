module
public import Parisi.GuerraFinite.Statements.Marks
import Mathlib.MeasureTheory.Integral.Pi

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory Set

private theorem gfIid_toMeasure_eq_pi (V : Type) [Fintype V] :
    (Parisi.iid V).toMeasure = Measure.pi (fun _ : V => Parisi.standard) := by
  unfold Parisi.iid Parisi.standard
  rw [Measure.coe_toProbabilityMeasure, Measure.infinitePi_eq_pi]

private instance gfStandardProb : IsProbabilityMeasure Parisi.standard := by
  unfold Parisi.standard
  infer_instance

private theorem gfExp_siteSum {V : Type} [Fintype V] (θ s : ℝ) (f : ℝ → ℝ) (x z : V → ℝ) :
    Real.exp (θ * Parisi.gfSiteSum f (Parisi.gfShift s x z)) =
      ∏ i, Real.exp (θ * f (x i + Real.sqrt s * z i)) := by
  unfold Parisi.gfSiteSum Parisi.gfShift
  rw [Finset.mul_sum, Real.exp_sum]

private theorem gfScalar_pos (θ s h : ℝ) (f : ℝ → ℝ)
    (hint : Integrable (fun z => Real.exp (θ * f (h + Real.sqrt s * z))) Parisi.standard) :
    0 < ∫ z, Real.exp (θ * f (h + Real.sqrt s * z)) ∂Parisi.standard := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun z => Real.exp (θ * f (h + Real.sqrt s * z))) = univ :=
    Set.eq_univ_of_forall fun z => (Real.exp_pos _).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

private theorem gfSmooth_eq (θ s : ℝ) (f : ℝ → ℝ) (h : ℝ) (hθ : θ ≠ 0) :
    Real.log (∫ z, Real.exp (θ * f (h + Real.sqrt s * z)) ∂Parisi.standard) / θ =
      Parisi.smooth θ s f h := by
  unfold Parisi.smooth
  simp only [hθ, ↓reduceIte]

public theorem GFSiteStep : Parisi.GFSiteStepStatement := by
  intro hS V _ θ s f x hθ hs hf
  have hθ0 : θ ≠ 0 := ne_of_gt hθ.1
  have hθI : θ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hθ
  have hint : ∀ h : ℝ,
      Integrable (fun z => Real.exp (θ * f (h + Real.sqrt s * z))) Parisi.standard :=
    fun h => ((hS.2 θ hθI s hs f hf).2.1 h).2
  have hpos : ∀ i : V,
      0 < ∫ z, Real.exp (θ * f (x i + Real.sqrt s * z)) ∂Parisi.standard :=
    fun i => gfScalar_pos θ s (x i) f (hint (x i))
  have hprod : ∫ z, Real.exp (θ * Parisi.gfSiteSum f (Parisi.gfShift s x z))
      ∂(Parisi.iid V).toMeasure =
      ∏ i, ∫ z, Real.exp (θ * f (x i + Real.sqrt s * z)) ∂Parisi.standard := by
    rw [gfIid_toMeasure_eq_pi V]
    rw [show (fun z : V → ℝ => Real.exp (θ * Parisi.gfSiteSum f (Parisi.gfShift s x z))) =
        fun z : V → ℝ => ∏ i, Real.exp (θ * f (x i + Real.sqrt s * z i)) from
      funext fun z => gfExp_siteSum θ s f x z]
    exact integral_fintype_prod_eq_prod (μ := fun _ : V => Parisi.standard)
      (fun i y => Real.exp (θ * f (x i + Real.sqrt s * y)))
  have hlog : Real.log (∏ i, ∫ z, Real.exp (θ * f (x i + Real.sqrt s * z)) ∂Parisi.standard) =
      ∑ i, Real.log (∫ z, Real.exp (θ * f (x i + Real.sqrt s * z)) ∂Parisi.standard) :=
    Real.log_prod (fun i _ => (hpos i).ne')
  rw [hprod, hlog, Finset.sum_div]
  unfold Parisi.gfSiteSum
  exact Finset.sum_congr rfl fun i _ => gfSmooth_eq θ s f (x i) hθ0

end Parisi.GuerraFinite.Proofs
