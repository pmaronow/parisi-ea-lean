module
public import Parisi.RetentionIdentity.Statements.Edges

open MeasureTheory

namespace Parisi.RetentionIdentity.Proofs

private theorem sq_le_one_of_abs_le {x : ℝ} (h : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  rw [sq_le_one_iff_abs_le_one]
  exact h

private theorem sq_twoPoint_integrable {V : Type} (E : Parisi.Law (Parisi.Law (Parisi.Spin V)))
    (i j : V) (hm : Measurable (fun G : Parisi.Law (Parisi.Spin V) => Parisi.twoPoint G i j))
    (hb : ∀ G : Parisi.Law (Parisi.Spin V), |Parisi.twoPoint G i j| ≤ 1) :
    Integrable (fun G : Parisi.Law (Parisi.Spin V) => Parisi.twoPoint G i j ^ 2) E.toMeasure := by
  refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun G => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_one_of_abs_le (hb G)

private theorem integral_le_one_of_le_one {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hf : Integrable f μ) (hb : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂μ ≤ 1 := by
  calc ∫ x, f x ∂μ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono hf (integrable_const 1) (fun x => hb x)
    _ = 1 := by simp

end Parisi.RetentionIdentity.Proofs

namespace Parisi.RetentionIdentity.Proofs

public theorem riPairRangeStep : Parisi.riPairRangeStepStatement := by
  unfold Parisi.riPairRangeStepStatement Parisi.riPairRangeStatement
  intro _ hS
  unfold Parisi.riSignTestStatement at hS
  intro V _ _ p K i j
  obtain ⟨hm, hG⟩ := hS V i j
  have hb : ∀ G : Parisi.Law (Parisi.Spin V), |Parisi.twoPoint G i j| ≤ 1 := fun G => (hG G).2
  have hint := sq_twoPoint_integrable (Parisi.profileEnsemble p K) i j hm hb
  refine ⟨hint, ?_, ?_⟩
  · unfold Parisi.Local.pairQ
    exact integral_nonneg fun G => sq_nonneg _
  · unfold Parisi.Local.pairQ
    exact integral_le_one_of_le_one _ _ hint fun G => sq_le_one_of_abs_le (hb G)

end Parisi.RetentionIdentity.Proofs
