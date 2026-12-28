module
public import Parisi.ExchangeScore.Statements.Trace

namespace Parisi.ExchangeScore.Proofs

open Parisi Parisi.Spatial MeasureTheory Set

private theorem heatRate_eq_scale {I : Type} [Fintype I] [DecidableEq I]
    (v w : I → ℝ) (f g : (I → ℝ) → ℝ) (c θ : ℝ)
    (hint : ∀ j : I, Integrable
      (fun z => Parisi.Local.secondDir f (Parisi.Local.heatPoint v w θ z) (Pi.single j 1))
      (Parisi.iid I).toMeasure)
    (htr : ∀ z : I → ℝ,
      ∑ j, (w j - v j) / 2 * Parisi.Local.secondDir f (Parisi.Local.heatPoint v w θ z) (Pi.single j 1)
        = c * g (Parisi.Local.heatPoint v w θ z)) :
    Parisi.Local.heatRate v w f θ = c * Parisi.Local.heatMean v w g θ := by
  have h1 : ∀ j : I,
      (w j - v j) / 2 * ∫ z, Parisi.Local.secondDir f (Parisi.Local.heatPoint v w θ z) (Pi.single j 1)
          ∂(Parisi.iid I).toMeasure
        = ∫ z, (w j - v j) / 2 * Parisi.Local.secondDir f (Parisi.Local.heatPoint v w θ z)
            (Pi.single j 1) ∂(Parisi.iid I).toMeasure :=
    fun j => (integral_const_mul _ _).symm
  have h2 : ∫ z, ∑ j, (w j - v j) / 2 * Parisi.Local.secondDir f (Parisi.Local.heatPoint v w θ z)
        (Pi.single j 1) ∂(Parisi.iid I).toMeasure
      = ∑ j, ∫ z, (w j - v j) / 2 * Parisi.Local.secondDir f (Parisi.Local.heatPoint v w θ z)
          (Pi.single j 1) ∂(Parisi.iid I).toMeasure :=
    integral_finsetSum _ (fun j _ => (hint j).const_mul _)
  have h3 : ∫ z, ∑ j, (w j - v j) / 2 * Parisi.Local.secondDir f (Parisi.Local.heatPoint v w θ z)
        (Pi.single j 1) ∂(Parisi.iid I).toMeasure
      = ∫ z, c * g (Parisi.Local.heatPoint v w θ z) ∂(Parisi.iid I).toMeasure :=
    integral_congr_ae (ae_of_all _ htr)
  unfold Parisi.Local.heatRate Parisi.Local.heatMean
  rw [Finset.sum_congr rfl (fun j _ => h1 j), ← h2, h3, integral_const_mul]

public theorem XsRate : Parisi.XsRateStatement := by
  intro d L p x s B h n U hOK hT
  unfold Parisi.xsHeatOK at hOK
  unfold Parisi.xsTrace at hT
  have hEq : ∀ θ ∈ Icc (0 : ℝ) 1,
      Parisi.Local.heatRate (Parisi.xsV p d L) (Parisi.xsW p x s) (Parisi.xsEval B h U) θ
        = p.t * Parisi.Local.heatMean (Parisi.xsV p d L) (Parisi.xsW p x s)
            (Parisi.xsEval B h (fun σ => U σ * score n x s σ)) θ := by
    intro θ hθ
    exact heatRate_eq_scale (I := Parisi.XsJ d L) (Parisi.xsV p d L) (Parisi.xsW p x s)
      (Parisi.xsEval B h U) (Parisi.xsEval B h (fun σ => U σ * score n x s σ)) p.t θ
      (hOK.2 θ hθ).2.1
      (fun z => hT (Parisi.Local.heatPoint (Parisi.xsV p d L) (Parisi.xsW p x s) θ z))
  unfold Parisi.xsClosed Parisi.xsFixed
  refine ⟨?_, fun θ hθ => ?_⟩
  · exact hOK.1.congr (fun θ hθ => (hEq θ hθ).symm)
  · exact (hOK.2 θ hθ).2.2.congr_deriv (hEq θ hθ)

end Parisi.ExchangeScore.Proofs
