module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

open MeasureTheory ProbabilityTheory

private theorem sq_integral_le_integral_sq {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ)
    (hg : Integrable g μ) (hg2 : Integrable (fun z => g z ^ 2) μ) :
    (∫ z, g z ∂μ) ^ 2 ≤ ∫ z, g z ^ 2 ∂μ := by
  have hm : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hg2
  have h := variance_nonneg g μ
  rw [variance_eq_sub hm] at h
  simp only [Pi.pow_apply] at h
  linarith

private theorem sensAvg_sq_eq {V : Type} [Fintype V] [DecidableEq V]
    (a : Noise V) (f : Noise V → ℝ) (z : Noise V) :
    sensAvg a (fun y => f y ^ 2) z = sensCov a f f z + sensAvg a f z ^ 2 := by
  have h : (fun y => f y * f y) = (fun y => f y ^ 2) := funext fun y => (sq (f y)).symm
  unfold sensCov
  rw [h]
  ring

public theorem SensTotalVariance : Parisi.SensTotalVarianceStatement := by
  intro hAvg hCov hMom V _ _ a P hP L f hf hf2
  obtain ⟨-, hgI, hg2, -⟩ := hAvg V a L f hf
  obtain ⟨-, hcI, -⟩ := hCov V a L L f f hf hf
  obtain ⟨hMean, hSecond⟩ := hMom V a P hP L f hf hf2

  have hsum : ∫ z, sensAvg a (fun y => f y ^ 2) z ∂(sensNoise V) =
      ∫ z, sensCov a f f z ∂(sensNoise V) + ∫ z, sensAvg a f z ^ 2 ∂(sensNoise V) := by
    rw [← integral_add hcI hg2]
    congr 1
    funext z
    exact sensAvg_sq_eq a f z

  have hA : ∫ z, sensAvg a (fun y => f y ^ 2) z ∂(sensNoise V) =
      ∫ z, f z ^ 2 ∂P.toMeasure := hSecond
  have hMean' : ∫ z, f z ∂P.toMeasure = ∫ z, sensAvg a f z ∂(sensNoise V) := hMean.symm
  have hECov : ∫ z, sensCov a f f z ∂(sensNoise V) =
      ∫ z, f z ^ 2 ∂P.toMeasure - ∫ z, sensAvg a f z ^ 2 ∂(sensNoise V) := by
    linarith [hsum, hA]
  have hJ := sq_integral_le_integral_sq (sensNoise V) (sensAvg a f) hgI hg2
  unfold sensECov varOf
  rw [hMean', hECov]
  linarith [hJ]

end Parisi.Sensitivity.Proofs
