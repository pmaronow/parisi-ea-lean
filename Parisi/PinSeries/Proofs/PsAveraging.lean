module
public import Parisi.PinSeries.Statements.Average

namespace Parisi.PinSeries.Proofs

open MeasureTheory Set

theorem psMass_measurable {d : Dim} {L : Side} (s : Set (Spin (Torus d L)))
    (hs : MeasurableSet s) :
    Measurable (fun G : Law (Spin (Torus d L)) => G.toMeasure.real s) := by
  have h : Measurable (fun G : Law (Spin (Torus d L)) => G.toMeasure s) :=
    (Measure.measurable_coe hs).comp measurable_subtype_coe
  exact h.ennreal_toReal

theorem pinEvent_measurable {d : Dim} {L : Side} (B : Finset (Torus d L)) :
    MeasurableSet (pinEvent B) := by
  have h : pinEvent B = ⋂ x ∈ (B : Set (Torus d L)),
      (fun σ : Spin (Torus d L) => σ x) ⁻¹' {true} := by
    ext σ
    simp [pinEvent]
  rw [h]
  exact MeasurableSet.biInter (Finset.countable_toSet B)
    fun x _ => measurable_pi_apply x (measurableSet_singleton true)

theorem psEval_abs_le {d : Dim} {L : Side} (U : Spatial.Test d L) (M : ℝ)
    (hM : ∀ σ, |U σ| ≤ M) (G : Law (Spin (Torus d L))) : |psEval G U| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := (replicas G).toMeasure) (f := U) (C := M)
    (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact hM σ)
  unfold psEval
  simpa [Real.norm_eq_abs] using h

theorem psEval_nonneg' {d : Dim} {L : Side} (U : Spatial.Test d L) (hU0 : ∀ σ, 0 ≤ U σ)
    (G : Law (Spin (Torus d L))) : 0 ≤ psEval G U :=
  integral_nonneg fun σ => hU0 σ

public theorem PsAveraging : Parisi.PsAveragingStatement := by
  unfold Parisi.PsAveragingStatement
  intro hprod htest X Y _ _ μ ν _ _ d L G C B n U hFirst hU0 hGm hpinm hsec
  unfold PsTestStatement at htest
  dsimp only [psBounds] at hsec ⊢
  obtain ⟨-, ⟨M, -, hM⟩, -, hpsm⟩ := htest d L n U hFirst
  have hfm : Measurable (fun z => psEval (G z) U) := hpsm.comp hGm
  have hhm : Measurable (fun z => psEval (pinned (G z) B) U) := hpsm.comp hpinm
  have hfI : Integrable (fun z => psEval (G z) U) (μ.prod ν) :=
    Integrable.of_bound hfm.aestronglyMeasurable M
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact psEval_abs_le U M hM (G z))
  have hhI : Integrable (fun z => psEval (pinned (G z) B) U) (μ.prod ν) :=
    Integrable.of_bound hhm.aestronglyMeasurable M
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact psEval_abs_le U M hM (pinned (G z) B))
  have hmass : Measurable (fun G' : Law (Spin (Torus d L)) => G'.toMeasure.real (pinEvent B)) :=
    psMass_measurable (pinEvent B) (pinEvent_measurable B)
  have hread : ∀ q : ℝ, 0 ≤ q →
      Integrable (fun z => psRead B q U (G z)) (μ.prod ν) ∧
      (∫ z, psRead B q U (G z) ∂(μ.prod ν)) ≤
        Spatial.pinCost C B.card n q * ∫ z, psEval (G z) U ∂(μ.prod ν) := by
    intro q hq
    have hpm : Measurable (fun z => psRead B q U (G z)) := by
      unfold psRead
      exact ((hmass.comp hGm).pow_const (-q)).mul hfm
    have hnn : ∀ z, 0 ≤ psRead B q U (G z) := by
      intro z
      unfold psRead
      exact mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (psEval_nonneg' U hU0 (G z))
    exact hprod X Y μ ν (fun z => psRead B q U (G z)) (fun z => psEval (G z) U)
      (Spatial.pinCost C B.card n q) hpm hnn hfI fun x => (hsec x).2.2.1 q hq
  refine ⟨hfI, hhI, hread, fun hel => ?_⟩
  have hsecE : ∀ x, (Spatial.pinCost C B.card n 0)⁻¹ * (∫ y, psEval (G (x, y)) U ∂ν) ≤
      (∫ y, psEval (pinned (G (x, y)) B) U ∂ν) ∧
      (∫ y, psEval (pinned (G (x, y)) B) U ∂ν) ≤
        Spatial.pinCost C B.card n 0 * ∫ y, psEval (G (x, y)) U ∂ν :=
    fun x => (hsec x).2.2.2 hel
  have hFi : Integrable (fun x => ∫ y, psEval (G (x, y)) U ∂ν) μ := hfI.integral_prod_left
  have hHi : Integrable (fun x => ∫ y, psEval (pinned (G (x, y)) B) U ∂ν) μ :=
    hhI.integral_prod_left
  have hF : ∫ z, psEval (G z) U ∂(μ.prod ν) = ∫ x, ∫ y, psEval (G (x, y)) U ∂ν ∂μ :=
    integral_prod _ hfI
  have hH : ∫ z, psEval (pinned (G z) B) U ∂(μ.prod ν) =
      ∫ x, ∫ y, psEval (pinned (G (x, y)) B) U ∂ν ∂μ :=
    integral_prod _ hhI
  rw [hF, hH]
  refine ⟨?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono (hFi.const_mul _) hHi (fun x => (hsecE x).1)
  · rw [← integral_const_mul]
    exact integral_mono hHi (hFi.const_mul _) (fun x => (hsecE x).2)

end Parisi.PinSeries.Proofs
