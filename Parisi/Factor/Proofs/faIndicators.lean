module
public import Parisi.Factor.Statements.Law

namespace Parisi.Factor.Proofs

open MeasureTheory

private lemma indicator_one_bounded {Y : Type} [MeasurableSpace Y] (S : Set Y) (y : Y) :
    |S.indicator (fun _ : Y => (1 : ℝ)) y| ≤ 1 := by
  unfold Set.indicator
  split_ifs <;> norm_num

private lemma indicator_comp_eq {Ω Y : Type} (X : Ω → Y) (S : Set Y) :
    (fun ω => S.indicator (fun _ : Y => (1 : ℝ)) (X ω)) =
      (X ⁻¹' S).indicator (fun _ : Ω => (1 : ℝ)) := by
  funext ω
  by_cases hω : X ω ∈ S <;> simp [hω]

private lemma map_eq_of_indicators {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    (Q : Law Ω) (P : Law Y) (X : Ω → Y) (hX : Measurable X)
    (h : ∀ f : Y → ℝ, Measurable f → (∀ y, |f y| ≤ 1) →
      (∫ ω, f (X ω) ∂Q.toMeasure) = ∫ y, f y ∂P.toMeasure) :
    Q.toMeasure.map X = P.toMeasure := by
  ext S hS
  rw [Measure.map_apply hX hS]
  have hmeas : Measurable (S.indicator (fun _ : Y => (1 : ℝ))) :=
    measurable_const.indicator hS
  have h1 := h _ hmeas (indicator_one_bounded S)
  have hpre : MeasurableSet (X ⁻¹' S) := hX hS
  rw [indicator_comp_eq X S, integral_indicator_const (1 : ℝ) hpre,
    integral_indicator_const (1 : ℝ) hS] at h1
  simp only [smul_eq_mul, mul_one] at h1
  have h2 : ENNReal.ofReal (Q.toMeasure.real (X ⁻¹' S)) = Q.toMeasure (X ⁻¹' S) :=
    ofReal_measureReal
  have h3 : ENNReal.ofReal (P.toMeasure.real S) = P.toMeasure S :=
    ofReal_measureReal
  rw [← h2, ← h3, h1]

public theorem faIndicators : Parisi.faIndicatorsStatement := by
  intro Ω Y _ _ Q P X hX h
  exact ⟨hX, map_eq_of_indicators Q P X hX h⟩

end Parisi.Factor.Proofs
