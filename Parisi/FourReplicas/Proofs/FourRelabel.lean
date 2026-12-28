module
public import Parisi.FourReplicas.Statements.Pivot

namespace Parisi.FourReplicas.Proofs

open MeasureTheory Parisi

private lemma permute_measurable (e : Equiv.Perm ℕ) :
    Measurable (fun (R : Arr) i j => R (e i) (e j)) := by
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply (e j)).comp (measurable_pi_apply (e i))

private lemma permute_continuous (e : Equiv.Perm ℕ) :
    Continuous (fun (R : Arr) i j => R (e i) (e j)) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (e j)).comp (continuous_apply (e i))

private lemma integrable_of_continuous {H : Arr → ℝ} (hH : Continuous H) (Λ : Law Arr) :
    Integrable H Λ.toMeasure :=
  hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

public theorem FourRelabel : Parisi.FourRelabelStatement := by
  intro Λ hΛ e
  refine ⟨permute_measurable e, ?_⟩
  intro H G hH hG
  have hT := permute_continuous e
  have hTm := permute_measurable e
  have hae : (fun R : Arr => H (fun i j => R (e i) (e j))) =ᵐ[Λ.toMeasure] G := by
    filter_upwards [hΛ.1] with R hR using hG R hR
  have hHT : Integrable (fun R : Arr => H (fun i j => R (e i) (e j))) Λ.toMeasure :=
    integrable_of_continuous (hH.comp hT) Λ
  have hGi : Integrable G Λ.toMeasure := hHT.congr hae
  have hHi : Integrable H Λ.toMeasure := integrable_of_continuous hH Λ
  refine ⟨hHi, hGi, ?_⟩
  have hmap : Λ.toMeasure.map (fun (R : Arr) i j => R (e i) (e j)) = Λ.toMeasure := by
    have h := congrArg ProbabilityMeasure.toMeasure (hΛ.2 e)
    rwa [ProbabilityMeasure.toMeasure_map] at h
  calc ∫ R, G R ∂Λ.toMeasure
      = ∫ R, H (fun i j => R (e i) (e j)) ∂Λ.toMeasure := integral_congr_ae hae.symm
    _ = ∫ R, H R ∂(Λ.toMeasure.map (fun (R : Arr) i j => R (e i) (e j))) :=
        (integral_map hTm.aemeasurable hH.aestronglyMeasurable).symm
    _ = ∫ R, H R ∂Λ.toMeasure := by rw [hmap]

end Parisi.FourReplicas.Proofs
