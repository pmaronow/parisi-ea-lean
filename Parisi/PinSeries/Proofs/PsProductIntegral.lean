module
public import Parisi.PinSeries.Statements.Average

namespace Parisi.PinSeries.Proofs

open MeasureTheory

public theorem PsProductIntegral : Parisi.PsProductIntegralStatement := by
  unfold Parisi.PsProductIntegralStatement
  intro X Y _ _ μ ν _ _ f g c hf hf0 hg hsec

  have hGi : Integrable (fun x => ∫ y, g (x, y) ∂ν) μ :=
    hg.integral_prod_left
  have hFm : StronglyMeasurable (fun x => ∫ y, f (x, y) ∂ν) :=
    hf.stronglyMeasurable.integral_prod_right'
  have hFnn : ∀ x, 0 ≤ ∫ y, f (x, y) ∂ν :=
    fun x => integral_nonneg (fun y => hf0 (x, y))

  have hb : ∀ x, ‖∫ y, f (x, y) ∂ν‖ ≤ |c| * ‖∫ y, g (x, y) ∂ν‖ := by
    intro x
    rw [Real.norm_of_nonneg (hFnn x), Real.norm_eq_abs]
    calc ∫ y, f (x, y) ∂ν ≤ c * ∫ y, g (x, y) ∂ν := (hsec x).2
      _ ≤ |c * ∫ y, g (x, y) ∂ν| := le_abs_self _
      _ = |c| * |∫ y, g (x, y) ∂ν| := abs_mul _ _

  have hFi : Integrable (fun x => ∫ y, f (x, y) ∂ν) μ :=
    Integrable.mono' (hGi.norm.const_mul |c|) hFm.aestronglyMeasurable
      (ae_of_all _ fun x => hb x)

  have hnorm_eq : (fun x => ∫ y, ‖f (x, y)‖ ∂ν) = fun x => ∫ y, f (x, y) ∂ν := by
    funext x
    congr 1
    funext y
    exact Real.norm_of_nonneg (hf0 (x, y))
  have hfi : Integrable f (μ.prod ν) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).2
      ⟨ae_of_all _ fun x => (hsec x).1, ?_⟩
    rw [hnorm_eq]
    exact hFi
  refine ⟨hfi, ?_⟩
  rw [integral_prod f hfi, integral_prod g hg]
  calc ∫ x, ∫ y, f (x, y) ∂ν ∂μ
      ≤ ∫ x, c * ∫ y, g (x, y) ∂ν ∂μ :=
        integral_mono hFi (hGi.const_mul c) (fun x => (hsec x).2)
    _ = c * ∫ x, ∫ y, g (x, y) ∂ν ∂μ := integral_const_mul c _

end Parisi.PinSeries.Proofs
