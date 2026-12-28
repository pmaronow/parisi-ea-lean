module
public import Parisi.PinSeries.Statements.Basics

namespace Parisi.PinSeries.Proofs

open MeasureTheory ProbabilityTheory Set

private theorem pinEvent_empty_eq_univ (V : Type) :
    Parisi.pinEvent (∅ : Finset V) = univ := by
  ext σ
  simp [Parisi.pinEvent]

private theorem pinned_empty_eq (V : Type) (G : Parisi.Law (Parisi.Spin V)) :
    Parisi.pinned G ∅ = G := by
  have h : G.toMeasure (Parisi.pinEvent (∅ : Finset V)) ≠ 0 := by
    rw [pinEvent_empty_eq_univ, measure_univ]
    exact one_ne_zero
  unfold Parisi.pinned
  refine (dite_eq_right h).trans ?_
  apply Subtype.ext
  show ProbabilityTheory.cond G.toMeasure (Parisi.pinEvent (∅ : Finset V)) = G.toMeasure
  rw [pinEvent_empty_eq_univ]
  exact cond_univ G.toMeasure

private theorem ambient_isProbabilityMeasure (d : Parisi.Dim) (L : Parisi.Side) :
    IsProbabilityMeasure (Parisi.Spatial.ambient d L) := by
  unfold Parisi.Spatial.ambient Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

private theorem psEval_abs_le {d : Parisi.Dim} {L : Parisi.Side}
    {U : Parisi.Spatial.Test d L} {M : ℝ} (hM : ∀ σ, |U σ| ≤ M)
    (G : Parisi.Law (Parisi.Spin (Parisi.Torus d L))) :
    |Parisi.psEval G U| ≤ M := by
  have h := norm_integral_le_of_norm_le_const
    (μ := (Parisi.replicas G).toMeasure) (f := U) (C := M)
    (Filter.Eventually.of_forall fun σ => by
      rw [Real.norm_eq_abs]
      exact hM σ)
  rw [probReal_univ, mul_one] at h
  unfold Parisi.psEval
  rw [← Real.norm_eq_abs]
  exact h

public theorem PsAmbientLaw : Parisi.PsAmbientLawStatement := by
  intro hK hT d L
  refine ⟨ambient_isProbabilityMeasure d L, fun G => pinned_empty_eq _ G, ?_⟩
  intro p K a B n U hU
  have : IsProbabilityMeasure (Parisi.Spatial.ambient d L) :=
    ambient_isProbabilityMeasure d L
  obtain ⟨_, ⟨M, _, hM⟩, _, hmeas⟩ := hT d L n U hU
  obtain ⟨_, _, _, _, _, hA6, _⟩ := hK p d L
  have hcond : Measurable ((Parisi.Spatial.auxSpin p K a).conditionPlus B) :=
    (hA6 K a B).1
  refine Integrable.of_bound (hmeas.comp hcond).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact psEval_abs_le hM _

end Parisi.PinSeries.Proofs
