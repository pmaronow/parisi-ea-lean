module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory
open Parisi Parisi.PC

private lemma spin_measurable {d : Dim} {L : Side} (F : Spin (Torus d L) → ℝ) :
    Measurable F :=
  measurable_of_finite F

private lemma fill_one_zero {d : Dim} {L : Side} (s : Fin 1 → Spin (Torus d L)) :
    Parisi.Spatial.fill 1 s 0 = s 0 := by
  simp [Parisi.Spatial.fill]

private lemma envelope_eq {d : Dim} {L : Side} (F : Spin (Torus d L) → ℝ)
    (P : Noise (Torus d L) → ℝ) (z : Noise (Torus d L)) :
    Parisi.Spatial.envelope 1 (gridTest F P) z =
      (Finset.univ : Finset (Fin 1 → Spin (Torus d L))).sup' Finset.univ_nonempty
        (fun s => |P z * F (s 0)|) := by
  simp only [Parisi.Spatial.envelope, gridTest, fill_one_zero]

private lemma envelope_bounds {d : Dim} {L : Side} (F : Spin (Torus d L) → ℝ)
    (P : Noise (Torus d L) → ℝ) (hF : ∀ σ, |F σ| ≤ 1) (z : Noise (Torus d L)) :
    0 ≤ Parisi.Spatial.envelope 1 (gridTest F P) z ∧
      Parisi.Spatial.envelope 1 (gridTest F P) z ≤ |P z| := by
  rw [envelope_eq]
  constructor
  · let s0 : Fin 1 → Spin (Torus d L) := fun _ _ => true
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun s : Fin 1 → Spin (Torus d L) => |P z * F (s 0)|)
        (Finset.mem_univ s0))
  · apply Finset.sup'_le
    intro s _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hF _)

private lemma envelope_measurable {d : Dim} {L : Side} (F : Spin (Torus d L) → ℝ)
    (P : Noise (Torus d L) → ℝ) (hP : Measurable P) :
    Measurable (Parisi.Spatial.envelope 1 (gridTest F P)) := by
  have h : Parisi.Spatial.envelope 1 (gridTest F P) =
      (Finset.univ : Finset (Fin 1 → Spin (Torus d L))).sup' Finset.univ_nonempty
        (fun s => fun z => |P z * F (s 0)|) := by
    funext z
    rw [envelope_eq, Finset.sup'_apply]
  rw [h]
  apply Finset.measurable_sup'
  intro s _
  exact continuous_abs.measurable.comp (hP.mul measurable_const)

private lemma gridTest_first {d : Dim} {L : Side} (F : Spin (Torus d L) → ℝ)
    (P : Noise (Torus d L) → ℝ) (z : Noise (Torus d L)) :
    Parisi.Spatial.First 1 (gridTest F P z) := by
  unfold Parisi.Spatial.First
  intro σ τ h
  show P z * F (σ 0) = P z * F (τ 0)
  rw [h 0 zero_lt_one]

public theorem PCGridEnvelope : Parisi.PCGridEnvelopeStatement := by
  intro d L F P M hC hF hB
  dsimp only [gridBound] at hB
  obtain ⟨hP, hP2, hPM⟩ := hB
  unfold Parisi.PC.gridCauchy at hC
  dsimp only [gridEnvelope]
  have hprob : IsProbabilityMeasure (iid (Features (Torus d L))).toMeasure := inferInstance
  set μ := (iid (Features (Torus d L))).toMeasure with hμ
  have hb := envelope_bounds F P hF
  have hmeas := envelope_measurable F P hP
  have hsq : ∀ z, Parisi.Spatial.envelope 1 (gridTest F P) z ^ 2 ≤ P z ^ 2 := by
    intro z
    obtain ⟨h0, h1⟩ := hb z
    nlinarith [sq_abs (P z), abs_nonneg (P z)]
  have hI2 : Integrable (fun z => Parisi.Spatial.envelope 1 (gridTest F P) z ^ 2) μ := by
    have hae : ∀ᵐ z ∂μ, ‖Parisi.Spatial.envelope 1 (gridTest F P) z ^ 2‖ ≤ P z ^ 2 := by
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hsq z
    exact Integrable.mono' hP2 (hmeas.pow_const 2).aestronglyMeasurable hae
  have hI1 : Integrable (Parisi.Spatial.envelope 1 (gridTest F P)) μ := by
    have hae : ∀ᵐ z ∂μ, ‖Parisi.Spatial.envelope 1 (gridTest F P) z‖ ≤ 1 + P z ^ 2 := by
      refine ae_of_all _ fun z => ?_
      obtain ⟨h0, h1⟩ := hb z
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      nlinarith [sq_abs (P z), sq_nonneg (|P z| - 1)]
    exact Integrable.mono' ((integrable_const (1:ℝ)).add hP2) hmeas.aestronglyMeasurable hae

  have hC' := hC (Parisi.Spatial.envelope 1 (gridTest F P)) (fun _ => (1:ℝ)) hmeas
    measurable_const (fun z => (hb z).1) (fun _ => zero_le_one) hI2
    (by simp)
  obtain ⟨-, hineq⟩ := hC'
  have hone : ∫ _ : Noise (Torus d L), (1:ℝ) ∂μ = 1 := by simp
  have hint1 : ∫ z, Parisi.Spatial.envelope 1 (gridTest F P) z ∂μ ≤
      Real.sqrt (∫ z, Parisi.Spatial.envelope 1 (gridTest F P) z ^ 2 ∂μ) := by
    simp only [mul_one, one_pow, hone, Real.sqrt_one] at hineq
    exact hineq
  have hmono : ∫ z, Parisi.Spatial.envelope 1 (gridTest F P) z ^ 2 ∂μ ≤ ∫ z, P z ^ 2 ∂μ :=
    integral_mono hI2 hP2 (fun z => hsq z)
  have hsqrt : Real.sqrt (∫ z, Parisi.Spatial.envelope 1 (gridTest F P) z ^ 2 ∂μ) ≤ M :=
    (Real.sqrt_le_sqrt hmono).trans hPM
  refine ⟨?_, fun z => gridTest_first F P z, hI2, hI1, hsqrt, hint1.trans hsqrt⟩
  show Measurable (fun q : Noise (Torus d L) × (ℕ → Spin (Torus d L)) => P q.1 * F (q.2 0))
  exact (hP.comp measurable_fst).mul
    ((spin_measurable F).comp ((measurable_pi_apply 0).comp measurable_snd))

end Parisi.PinCoefficients.Proofs
