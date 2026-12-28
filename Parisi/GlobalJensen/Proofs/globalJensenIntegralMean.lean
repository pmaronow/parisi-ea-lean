module
public import Parisi.GlobalJensen.Statements.Integration

namespace Parisi.GlobalJensen.Proofs

open MeasureTheory

private theorem integrable_mean_fun {V Ω : Type} [Fintype V] [MeasurableSpace Ω]
    (μ : Parisi.Law Ω) (g : V → Ω → ℝ) (hg : ∀ x, Integrable (g x) μ.toMeasure) :
    Integrable (fun ω => Parisi.mean fun x => g x ω) μ.toMeasure := by
  unfold Parisi.mean
  exact (integrable_finsetSum (f := g) Finset.univ (fun x _ => hg x)).div_const _

private theorem integral_mean_eq {V Ω : Type} [Fintype V] [MeasurableSpace Ω]
    (μ : Parisi.Law Ω) (g : V → Ω → ℝ) (hg : ∀ x, Integrable (g x) μ.toMeasure) :
    (∫ ω, Parisi.mean (fun x => g x ω) ∂μ.toMeasure) =
      Parisi.mean (fun x => ∫ ω, g x ω ∂μ.toMeasure) := by
  unfold Parisi.mean
  rw [integral_div, integral_finsetSum (f := g) Finset.univ (fun x _ => hg x)]

public theorem globalJensenIntegralMean : Parisi.globalJensenIntegralMeanStatement := by
  intro V _ _ Ω _ μ f g hf hg hle
  have hmean : Integrable (fun ω => Parisi.mean fun x => g x ω) μ.toMeasure :=
    integrable_mean_fun μ g hg
  have hmono : (∫ ω, f ω ∂μ.toMeasure) ≤ ∫ ω, Parisi.mean (fun x => g x ω) ∂μ.toMeasure :=
    integral_mono hf hmean (fun ω => hle ω)
  exact hmono.trans_eq (integral_mean_eq μ g hg)

end Parisi.GlobalJensen.Proofs

public theorem Parisi.globalJensenIntegralMean : Parisi.globalJensenIntegralMeanStatement :=
  Parisi.GlobalJensen.Proofs.globalJensenIntegralMean
