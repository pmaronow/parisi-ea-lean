-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.FunctionalInequalities.Analysis.Semigroup.Generated.Generator
public import Parisi.Vendor.BL.FunctionalInequalities.KLS.LogConcave.WeightedGradient.Closure
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section

open MeasureTheory FunctionalInequalities.Analysis.Semigroup

open scoped RealInnerProductSpace

namespace FunctionalInequalities.KLS.LogConcave

open Energy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [FiniteDimensional ℝ V]

section FullDimensional

variable {ν : ProbabilityMeasure V} (m : Measure V) [m.IsAddHaarMeasure] (B : V →L[ℝ] V)

namespace HeatSemigroup

def operator (hν : LogConcave ν) (hi : (interior (ν : Measure V).support).Nonempty) {t : ℝ}
    (ht : 0 ≤ t) : Lp ℝ 2 (ν : Measure V) →L[ℝ] Lp ℝ 2 (ν : Measure V) :=
  FunctionalInequalities.Analysis.Semigroup.Generated.operator
    (hν.closedWeightedOperator m B hi) (hν.closedWeightedOperator_isClosed m B hi)
    (hν.dense_domain_closedWeightedOperator m B hi) ht

end HeatSemigroup

variable (hν : LogConcave ν) (hi : (interior (ν : Measure V).support).Nonempty)

namespace HeatSemigroup

theorem apply {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 (ν : Measure V)) :
    HeatSemigroup.operator m B hν hi ht f =
      FunctionalInequalities.Analysis.Semigroup.Generated.apply
        (hν.closedWeightedOperator m B hi) (hν.closedWeightedOperator_isClosed m B hi)
        (hν.dense_domain_closedWeightedOperator m B hi) t f :=
  rfl

theorem norm_apply_le {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 (ν : Measure V)) :
    ‖HeatSemigroup.operator m B hν hi ht f‖ ≤ ‖f‖ :=
  FunctionalInequalities.Analysis.Semigroup.Generated.norm_apply_le
    (hν.closedWeightedOperator m B hi) (hν.closedWeightedOperator_isClosed m B hi)
    (hν.dense_domain_closedWeightedOperator m B hi) ht f

theorem symmetric {t : ℝ} (ht : 0 ≤ t) (f g : Lp ℝ 2 (ν : Measure V)) :
    ⟪HeatSemigroup.operator m B hν hi ht f, g⟫ = ⟪f, HeatSemigroup.operator m B hν hi ht g⟫ :=
  FunctionalInequalities.Analysis.Semigroup.Generated.symmetric
    (hν.closedWeightedOperator m B hi) (hν.closedWeightedOperator_isClosed m B hi)
    (hν.dense_domain_closedWeightedOperator m B hi) ht f g

theorem zero (f : Lp ℝ 2 (ν : Measure V)) : HeatSemigroup.operator m B hν hi le_rfl f = f :=
  FunctionalInequalities.Analysis.Semigroup.Generated.zero_time
    (hν.closedWeightedOperator m B hi) (hν.closedWeightedOperator_isClosed m B hi)
    (hν.dense_domain_closedWeightedOperator m B hi) f

theorem add {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (f : Lp ℝ 2 (ν : Measure V)) :
    HeatSemigroup.operator m B hν hi (add_nonneg ht hu) f =
      HeatSemigroup.operator m B hν hi ht (HeatSemigroup.operator m B hν hi hu f) :=
  FunctionalInequalities.Analysis.Semigroup.Generated.add_time
    (hν.closedWeightedOperator m B hi) (hν.closedWeightedOperator_isClosed m B hi)
    (hν.dense_domain_closedWeightedOperator m B hi) ht hu f

theorem continuousOn (f : Lp ℝ 2 (ν : Measure V)) :
    ContinuousOn
      (fun t : ℝ =>
        FunctionalInequalities.Analysis.Semigroup.Generated.apply
          (hν.closedWeightedOperator m B hi) (hν.closedWeightedOperator_isClosed m B hi)
          (hν.dense_domain_closedWeightedOperator m B hi) t f)
      (Set.Ici 0) :=
  FunctionalInequalities.Analysis.Semigroup.Generated.continuousOn
    (hν.closedWeightedOperator m B hi) (hν.closedWeightedOperator_isClosed m B hi)
    (hν.dense_domain_closedWeightedOperator m B hi) f

theorem generator_limit (f : (adjointComp (hν.closedWeightedOperator m B hi)).domain)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, ∀ ht : 0 < t, t < δ →
      ‖t⁻¹ • (HeatSemigroup.operator m B hν hi ht.le f - f) +
        adjointComp (hν.closedWeightedOperator m B hi) f‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := FunctionalInequalities.Analysis.Semigroup.Generated.generator_limit
    (hν.closedWeightedOperator m B hi) (hν.closedWeightedOperator_isClosed m B hi)
    (hν.dense_domain_closedWeightedOperator m B hi) f hε
  exact ⟨δ, hδ, fun t ht htδ => h t ht htδ⟩

end HeatSemigroup

theorem inner_adjointComp_self_eq (f : (adjointComp (hν.closedWeightedOperator m B hi)).domain) :
    ⟪adjointComp (hν.closedWeightedOperator m B hi) f, (f : Lp ℝ 2 (ν : Measure V))⟫ =
      ‖hν.closedWeightedOperator m B hi ⟨f, f.2.2⟩‖ ^ 2 := by
  rw [inner_adjointComp (hν.dense_domain_closedWeightedOperator m B hi) f f.2.2,
    real_inner_self_eq_norm_sq]

end FullDimensional

section Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
  {μ : ProbabilityMeasure E} (m : Measure (Probability.affineSupport μ).direction)
  [m.IsAddHaarMeasure] (B : (Probability.affineSupport μ).direction →L[ℝ]
    (Probability.affineSupport μ).direction)

namespace HeatSemigroup

omit [CompleteSpace E] in

def intrinsic (hμ : LogConcave μ) {t : ℝ} (ht : 0 ≤ t) :
    Lp ℝ 2 (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) →L[ℝ]
      Lp ℝ 2 (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) :=
  HeatSemigroup.operator m B hμ.intrinsicMeasure hμ.interior_intrinsic_support_nonempty ht

end HeatSemigroup

end Intrinsic

end FunctionalInequalities.KLS.LogConcave
