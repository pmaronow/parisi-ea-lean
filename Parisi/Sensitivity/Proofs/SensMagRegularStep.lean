module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

open MeasureTheory

private theorem sensMag_continuous {V : Type} [Fintype V] [DecidableEq V]
    (a : Noise V) (j : Features V)
    (hw : ∀ σ : Spin V, Continuous fun z : Noise V => Parisi.Local.spinWeight a z σ) :
    Continuous (sensMag a j) := by
  unfold sensMag sensThermal
  exact continuous_finsetSum _ fun σ _ => (hw σ).mul continuous_const

private theorem sensMag_abs_le {V : Type} [Fintype V] [DecidableEq V]
    (a : Noise V) (j : Features V)
    (hsign : ∀ σ : Spin V, |feature σ j| = 1)
    (hthermal : ∀ z : Noise V, ∀ (F : Spin V → ℝ) (M : ℝ),
      (∀ σ, |F σ| ≤ M) → |sensThermal a z F| ≤ M)
    (z : Noise V) : |sensMag a j z| ≤ 1 :=
  hthermal z (fun σ => feature σ j) 1 (fun σ => (hsign σ).le)

public theorem SensMagRegularStep : Parisi.SensMagRegularStepStatement := by
  unfold Parisi.SensMagRegularStepStatement Parisi.SensMagRegularStatement
  intro hsign hweights hmom V _ _ a j
  obtain ⟨hcontw, hallz⟩ := hweights V a
  have hcont : Continuous (sensMag a j) := sensMag_continuous a j hcontw
  have hbd : ∀ z, |sensMag a j z| ≤ 1 :=
    sensMag_abs_le a j (fun σ => hsign V σ j) (fun z => (hallz z).2.2)
  have hmeas : Measurable (sensMag a j) := hcont.measurable
  have hsq : Integrable (fun z => sensMag a j z ^ 2) (sensNoise V) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hmeas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    show ‖sensMag a j z ^ 2‖ ≤ 1
    have h2 : sensMag a j z ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hbd z)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h2
  have hzj : Integrable (fun z : Noise V => z j) (sensNoise V) := (hmom (Features V)).1 j
  have hzs : Integrable (fun z : Noise V => z j * sensMag a j z) (sensNoise V) := by
    refine Integrable.mono' hzj.norm
      ((measurable_pi_apply j).mul hmeas).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    show ‖z j * sensMag a j z‖ ≤ ‖z j‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hbd z)
  refine ⟨hcont, hbd, hsq, hzs, ?_, ?_⟩
  · show 0 ≤ ∫ z, sensMag a j z ^ 2 ∂(sensNoise V)
    exact integral_nonneg fun z => sq_nonneg _
  · show ∫ z, sensMag a j z ^ 2 ∂(sensNoise V) ≤ 1
    have hle : ∀ z, sensMag a j z ^ 2 ≤ 1 := fun z => (sq_le_one_iff_abs_le_one _).2 (hbd z)
    have hmono := integral_mono hsq (integrable_const (1 : ℝ)) hle
    simpa using hmono

end Parisi.Sensitivity.Proofs
