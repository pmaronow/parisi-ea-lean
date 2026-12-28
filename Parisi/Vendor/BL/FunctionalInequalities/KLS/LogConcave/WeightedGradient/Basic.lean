-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.FunctionalInequalities.Energy.WeightedGradient.Closable
public import Parisi.Vendor.BL.FunctionalInequalities.Energy.WeightedGradient.Core
public import Parisi.Vendor.BL.FunctionalInequalities.KLS.LogConcave.Density.BorellRepresentation.Construction

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace FunctionalInequalities.KLS.LogConcave

open Energy Energy.Euclidean Probability

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [FiniteDimensional ℝ V]

section FullDimensional

variable {ν : ProbabilityMeasure V} (m : Measure V) [m.IsAddHaarMeasure]

section IntrinsicDensityBounds

omit [CompleteSpace V]

theorem absolutelyContinuous_haar (hν : LogConcave ν)
    (hi : (interior (ν : Measure V).support).Nonempty) : (ν : Measure V) ≪ m :=
  hν.absolutelyContinuous_of_interior_support_nonempty m hi

theorem frontier_support_eq_zero (hν : LogConcave ν)
    (hi : (interior (ν : Measure V).support).Nonempty) :
    (ν : Measure V) (frontier (ν : Measure V).support) = 0 :=
  hν.absolutelyContinuous_haar Measure.addHaar hi
    (hν.convex_support.addHaar_frontier Measure.addHaar)

theorem locallyDominates (hν : LogConcave ν)
    (hi : (interior (ν : Measure V).support).Nonempty) : LocallyDominates ν m := by
  obtain ⟨ρ, hρ⟩ := hν.exists_isBorellDensity_of_interior_support_nonempty m hi
    (hν.absolutelyContinuous_haar m hi)
  intro K hK hKΩ
  obtain ⟨a, b, ha, hab⟩ := hρ.exists_bounds_of_isCompact hK hKΩ
  set a' : ℝ≥0 := Real.toNNReal a with ha'
  have ha'0 : a' ≠ 0 := (Real.toNNReal_pos.mpr ha).ne'
  refine ⟨a'⁻¹, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  rw [Measure.smul_apply, Measure.restrict_apply hs, Measure.restrict_apply hs, smul_eq_mul,
    ENNReal.coe_inv ha'0]
  have hν' : (ν : Measure V) (s ∩ K) = ∫⁻ x in s ∩ K, ENNReal.ofReal (ρ x) ∂m := by
    rw [← hρ.withDensity_eq, withDensity_apply _ (hs.inter hK.measurableSet)]
  have hlow : (a' : ℝ≥0∞) * m (s ∩ K) ≤ (ν : Measure V) (s ∩ K) := by
    rw [hν', ← setLIntegral_const]
    refine setLIntegral_mono hρ.measurable.ennreal_ofReal fun x hx ↦ ?_
    exact ENNReal.ofReal_le_ofReal (hab x hx.2).1
  have ha'top : (a' : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have ha'0' : (a' : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha'0
  calc m (s ∩ K) = ((a' : ℝ≥0∞))⁻¹ * ((a' : ℝ≥0∞) * m (s ∩ K)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha'0' ha'top, one_mul]
    _ ≤ ((a' : ℝ≥0∞))⁻¹ * (ν : Measure V) (s ∩ K) := by gcongr

end IntrinsicDensityBounds

variable (B : V →L[ℝ] V)

abbrev weightedOperator (hν : LogConcave ν)
    (hi : (interior (ν : Measure V).support).Nonempty) :
    Lp ℝ 2 (ν : Measure V) →ₗ.[ℝ] Lp V 2 (ν : Measure V) :=
  Energy.WeightedGradient.operator ν B (hν.absolutelyContinuous_haar m hi)

theorem weightedOperator_isClosable (hν : LogConcave ν)
    (hi : (interior (ν : Measure V).support).Nonempty) :
    (hν.weightedOperator m B hi).IsClosable :=
  Energy.WeightedGradient.operator_isClosable ν B _ (hν.frontier_support_eq_zero hi)
    (hν.locallyDominates m hi)

theorem dense_domain_weightedOperator (hν : LogConcave ν)
    (hi : (interior (ν : Measure V).support).Nonempty) :
    Dense ((hν.weightedOperator m B hi).domain : Set (Lp ℝ 2 (ν : Measure V))) :=
  Energy.WeightedGradient.dense_domain_operator ν B _

theorem closure_domRestrict_eq_of_smoothCore_le (hν : LogConcave ν)
    (hi : (interior (ν : Measure V).support).Nonempty)
    {S : Submodule ℝ (Lp ℝ 2 (ν : Measure V))} (hS : Energy.WeightedGradient.smoothCore ν ≤ S)
    (hS' : S ≤ (hν.weightedOperator m B hi).domain) :
    ((hν.weightedOperator m B hi).domRestrict S).closure = (hν.weightedOperator m B hi).closure :=
  Energy.WeightedGradient.closure_domRestrict_eq_of_smoothCore_le ν B _
    (hν.frontier_support_eq_zero hi) (hν.weightedOperator_isClosable m B hi) hS hS'

theorem weighted_relaxation_of_mem (hν : LogConcave ν)
    (hi : (interior (ν : Measure V).support).Nonempty)
    (f : (hν.weightedOperator m B hi).closure.domain) :
    (PreEnergy.ofLinearPMap (hν.weightedOperator m B hi)).sequentialRelaxation f =
      (‖(hν.weightedOperator m B hi).closure f‖₊ ^ 2 : ℝ≥0) :=
  PreEnergy.sequentialRelaxation_ofLinearPMap_of_mem _ (hν.weightedOperator_isClosable m B hi) f

theorem weighted_relaxation_of_notMem (hν : LogConcave ν)
    (hi : (interior (ν : Measure V).support).Nonempty) {f : Lp ℝ 2 (ν : Measure V)}
    (hf : f ∉ (hν.weightedOperator m B hi).closure.domain) :
    (PreEnergy.ofLinearPMap (hν.weightedOperator m B hi)).sequentialRelaxation f = ⊤ :=
  PreEnergy.sequentialRelaxation_ofLinearPMap_of_notMem _ (hν.weightedOperator_isClosable m B hi) hf

theorem weighted_relaxation_toAmbient (hν : LogConcave ν)
    (hi : (interior (ν : Measure V).support).Nonempty)
    (f : (hν.weightedOperator m B hi).domain) :
    (PreEnergy.ofLinearPMap (hν.weightedOperator m B hi)).sequentialRelaxation f =
      ((PreEnergy.ofLinearPMap (hν.weightedOperator m B hi)).energy f : ℝ≥0∞) :=
  PreEnergy.sequentialRelaxation_ofLinearPMap_toAmbient _ (hν.weightedOperator_isClosable m B hi) f

theorem covariance_relaxation_eq_operator (hν : LogConcave ν)
    (hi : (interior (ν : Measure V).support).Nonempty)
    (hB : ∀ v, inner ℝ (Covariance.operator (ν : Measure V) v) v = ‖B v‖ ^ 2) :
    Energy.CovarianceGradient.relaxation ν =
      (PreEnergy.ofLinearPMap (hν.weightedOperator m B hi)).sequentialRelaxation :=
  Energy.CovarianceGradient.relaxation_eq_ofLinearPMap ν B _
    (hν.frontier_support_eq_zero hi) hB

end FullDimensional

section Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
  {μ : ProbabilityMeasure E} (m : Measure (Probability.affineSupport μ).direction)
  [m.IsAddHaarMeasure] (B : (Probability.affineSupport μ).direction →L[ℝ]
    (Probability.affineSupport μ).direction)

abbrev intrinsicWeightedOperator (hμ : LogConcave μ) :
    Lp ℝ 2 (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) →ₗ.[ℝ]
      Lp (Probability.affineSupport μ).direction 2
        (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction) :=
  hμ.intrinsicMeasure.weightedOperator m B hμ.interior_intrinsic_support_nonempty

section IntrinsicProperties

variable (hμ : LogConcave μ)

omit [CompleteSpace E]

include hμ in

theorem intrinsicWeightedOperator_isClosable :
    (hμ.intrinsicWeightedOperator m B).IsClosable :=
  hμ.intrinsicMeasure.weightedOperator_isClosable m B hμ.interior_intrinsic_support_nonempty

include hμ in

theorem dense_domain_intrinsicWeightedOperator :
    Dense ((hμ.intrinsicWeightedOperator m B).domain : Set (Lp ℝ 2
      (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction))) :=
  hμ.intrinsicMeasure.dense_domain_weightedOperator m B hμ.interior_intrinsic_support_nonempty

include hμ in

theorem closure_domRestrict_intrinsicWeightedOperator
    {S : Submodule ℝ (Lp ℝ 2
      (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction))}
    (hS : Energy.WeightedGradient.smoothCore (Probability.intrinsicMeasure μ) ≤ S)
    (hS' : S ≤ (hμ.intrinsicWeightedOperator m B).domain) :
    ((hμ.intrinsicWeightedOperator m B).domRestrict S).closure =
      (hμ.intrinsicWeightedOperator m B).closure :=
  hμ.intrinsicMeasure.closure_domRestrict_eq_of_smoothCore_le m B
    hμ.interior_intrinsic_support_nonempty hS hS'

include hμ in

theorem intrinsicCovariance_energy_eq_operator
    (hB :
      ∀ v,
        inner ℝ
            (Covariance.operator
              (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction)
              v)
            v =
          ‖B v‖ ^ 2) :
    Energy.CovarianceGradient.Intrinsic.energy μ =
      (PreEnergy.ofLinearPMap (hμ.intrinsicWeightedOperator m B)).sequentialRelaxation :=
  hμ.intrinsicMeasure.covariance_relaxation_eq_operator m B
    hμ.interior_intrinsic_support_nonempty hB

end IntrinsicProperties

end Intrinsic

end FunctionalInequalities.KLS.LogConcave
