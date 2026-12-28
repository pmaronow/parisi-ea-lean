module
public import Parisi.PinCoefficients.Statements.Moment

@[expose] public section
open MeasureTheory

namespace Parisi.PinCoefficients.Proofs

theorem pcMomIntegral_mass_integrable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (g : Ω → ℝ) (hg : Measurable g)
    (h01 : ∀ e, 0 ≤ g e ∧ g e ≤ 1) : Integrable g P := by
  refine Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun e => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h01 e).1]
  exact (h01 e).2

public theorem PCMomIntegral : Parisi.PCMomIntegralStatement := by
  intro X Ω _ _ P _ m r f C hm hsum hfm hf0 hfr hr
  have hmint : ∀ x, Integrable (m x) P := fun x =>
    pcMomIntegral_mass_integrable P (m x) (hm x).1 (hm x).2
  have hrsum : Integrable (fun e => ∑ x, r x e) P :=
    integrable_finsetSum Finset.univ (fun x _ => (hr x).1)
  have hfint : Integrable f P :=
    Integrable.mono' hrsum hfm.aestronglyMeasurable
      (ae_of_all _ fun e => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 e)]
        exact hfr e)
  refine ⟨hfint, ?_⟩
  have h1 : ∫ e, f e ∂P ≤ ∫ e, ∑ x, r x e ∂P :=
    integral_mono hfint hrsum hfr
  have h2 : ∫ e, ∑ x, r x e ∂P = ∑ x, ∫ e, r x e ∂P :=
    integral_finsetSum Finset.univ (fun x _ => (hr x).1)
  have h3 : ∑ x, ∫ e, r x e ∂P ≤ ∑ x, C * ∫ e, m x e ∂P :=
    Finset.sum_le_sum fun x _ => (hr x).2
  have h4 : ∑ x, C * ∫ e, m x e ∂P = C * ∑ x, ∫ e, m x e ∂P :=
    (Finset.mul_sum _ _ _).symm
  have h5 : ∑ x, ∫ e, m x e ∂P = ∫ e, ∑ x, m x e ∂P :=
    (integral_finsetSum Finset.univ (fun x _ => hmint x)).symm
  have h6 : ∫ e, ∑ x, m x e ∂P = 1 := by
    simp [hsum]
  calc ∫ e, f e ∂P ≤ ∫ e, ∑ x, r x e ∂P := h1
    _ = ∑ x, ∫ e, r x e ∂P := h2
    _ ≤ ∑ x, C * ∫ e, m x e ∂P := h3
    _ = C * ∑ x, ∫ e, m x e ∂P := h4
    _ = C * ∫ e, ∑ x, m x e ∂P := by rw [h5]
    _ = C := by rw [h6, mul_one]

end Parisi.PinCoefficients.Proofs
