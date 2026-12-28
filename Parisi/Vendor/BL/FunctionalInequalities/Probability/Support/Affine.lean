-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.FunctionalInequalities.Probability.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

noncomputable section

open MeasureTheory

namespace FunctionalInequalities.Probability

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

def affineSupport (μ : ProbabilityMeasure E) : AffineSubspace ℝ E :=
  affineSpan ℝ (μ : Measure E).support

theorem support_subset_affineSupport (μ : ProbabilityMeasure E) :
    (μ : Measure E).support ⊆ affineSupport μ :=
  subset_affineSpan ℝ _

theorem affineSupport_le_of_ae_mem (μ : ProbabilityMeasure E) (A : AffineSubspace ℝ E)
    (hA : IsClosed (A : Set E)) (hμ : ∀ᵐ x ∂(μ : Measure E), x ∈ A) :
    affineSupport μ ≤ A := by
  apply affineSpan_le.mpr
  exact Measure.support_subset_of_isClosed hA hμ

section Closedness

variable [FiniteDimensional ℝ E]

theorem isClosed_affineSupport (μ : ProbabilityMeasure E) :
    IsClosed (affineSupport μ : Set E) :=
  (affineSupport μ).closed_of_finiteDimensional

variable [BorelSpace E]

theorem measurableSet_affineSupport (μ : ProbabilityMeasure E) :
    MeasurableSet (affineSupport μ : Set E) :=
  (isClosed_affineSupport μ).measurableSet

end Closedness

section FullMeasure

variable [SecondCountableTopology E]

theorem measure_compl_affineSupport (μ : ProbabilityMeasure E) :
    (μ : Measure E) (affineSupport μ : Set E)ᶜ = 0 := by
  apply measure_mono_null (Set.compl_subset_compl.mpr (support_subset_affineSupport μ))
  exact Measure.measure_compl_support

theorem ae_mem_affineSupport (μ : ProbabilityMeasure E) :
    ∀ᵐ x ∂(μ : Measure E), x ∈ affineSupport μ := by
  filter_upwards [Measure.support_mem_ae (μ := (μ : Measure E))] with x hx
  exact support_subset_affineSupport μ hx

def supportPoint (μ : ProbabilityMeasure E) : E :=
  ((μ : Measure E).nonempty_support (IsProbabilityMeasure.ne_zero (μ : Measure E))).choose

omit [InnerProductSpace ℝ E] in

theorem supportPoint_mem_support (μ : ProbabilityMeasure E) :
    supportPoint μ ∈ (μ : Measure E).support :=
  ((μ : Measure E).nonempty_support
    (IsProbabilityMeasure.ne_zero (μ : Measure E))).choose_spec

end FullMeasure

section Coordinates

variable [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]

def origin (μ : ProbabilityMeasure E) : affineSupport μ :=
  ⟨supportPoint μ, support_subset_affineSupport μ (supportPoint_mem_support μ)⟩

instance instNonemptyAffineSupport (μ : ProbabilityMeasure E) : Nonempty (affineSupport μ) :=
  ⟨origin μ⟩

def coordinateEquiv (μ : ProbabilityMeasure E) :
    (affineSupport μ).direction ≃ᵃⁱ[ℝ] affineSupport μ :=
  AffineIsometryEquiv.vaddConst ℝ (origin μ)

def retraction (μ : ProbabilityMeasure E) (x : E) : affineSupport μ := by
    classical
    exact if hx : x ∈ affineSupport μ then ⟨x, hx⟩ else origin μ

omit [CompleteSpace E] in

theorem measurable_retraction (μ : ProbabilityMeasure E) : Measurable (retraction μ) := by
  classical
  change Measurable (fun x ↦
    if hx : x ∈ affineSupport μ then (⟨x, hx⟩ : affineSupport μ) else origin μ)
  exact Measurable.dite measurable_id measurable_const (measurableSet_affineSupport μ)

omit [CompleteSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

@[simp]
theorem coe_retraction_of_mem (μ : ProbabilityMeasure E) {x : E}
    (hx : x ∈ affineSupport μ) : (retraction μ x : E) = x := by
  classical
  simp [retraction, hx]

omit [CompleteSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

theorem coe_retraction_ae (μ : ProbabilityMeasure E) :
    (fun x ↦ (retraction μ x : E)) =ᵐ[(μ : Measure E)] fun x ↦ x := by
  filter_upwards [ae_mem_affineSupport μ] with x hx
  exact coe_retraction_of_mem μ hx

def intrinsicMap (μ : ProbabilityMeasure E) (x : E) : (affineSupport μ).direction :=
  (coordinateEquiv μ).symm (retraction μ x)

omit [CompleteSpace E] in

theorem measurable_intrinsicMap (μ : ProbabilityMeasure E) : Measurable (intrinsicMap μ) :=
  (coordinateEquiv μ).symm.continuous.measurable.comp (measurable_retraction μ)

def intrinsicMeasure (μ : ProbabilityMeasure E) :
    ProbabilityMeasure (affineSupport μ).direction :=

  have _hmeas := measurable_intrinsicMap μ
  μ.map (intrinsicMap μ)

def reconstruct (μ : ProbabilityMeasure E) : (affineSupport μ).direction →ᵃⁱ[ℝ] E :=
  (affineSupport μ).subtypeₐᵢ.comp (coordinateEquiv μ).toAffineIsometry

omit [CompleteSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

theorem continuous_reconstruct (μ : ProbabilityMeasure E) : Continuous (reconstruct μ) :=
  (reconstruct μ).continuous

omit [CompleteSpace E] [FiniteDimensional ℝ E] in

theorem measurable_reconstruct (μ : ProbabilityMeasure E) : Measurable (reconstruct μ) :=
  (reconstruct μ).continuous.measurable

omit [CompleteSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

@[simp]
theorem intrinsicMap_reconstruct (μ : ProbabilityMeasure E)
    (v : (affineSupport μ).direction) :
    intrinsicMap μ (reconstruct μ v) = v := by
  have hmem : reconstruct μ v ∈ affineSupport μ :=
    (coordinateEquiv μ v).property
  have hret : retraction μ (reconstruct μ v) = coordinateEquiv μ v := by
    apply Subtype.ext
    exact coe_retraction_of_mem μ hmem
  rw [intrinsicMap, hret]
  exact (coordinateEquiv μ).symm_apply_apply v

omit [CompleteSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

theorem reconstruct_intrinsicMap_ae (μ : ProbabilityMeasure E) :
    (fun x ↦ reconstruct μ (intrinsicMap μ x)) =ᵐ[(μ : Measure E)] fun x ↦ x := by
  filter_upwards [ae_mem_affineSupport μ] with x hx
  simp [reconstruct, intrinsicMap, coordinateEquiv, retraction, hx]

section IntrinsicMeasurePreserving

omit [CompleteSpace E]

theorem measurePreserving_intrinsicMap (μ : ProbabilityMeasure E) :
    MeasurePreserving (intrinsicMap μ) (μ : Measure E) (intrinsicMeasure μ : Measure _) :=
  ⟨measurable_intrinsicMap μ, rfl⟩

theorem measurePreserving_reconstruct (μ : ProbabilityMeasure E) :
    MeasurePreserving (reconstruct μ) (intrinsicMeasure μ : Measure _) (μ : Measure E) := by
  refine ⟨measurable_reconstruct μ, ?_⟩
  rw [intrinsicMeasure, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_reconstruct μ) (measurable_intrinsicMap μ)]
  have hcomp : reconstruct μ ∘ intrinsicMap μ =ᵐ[(μ : Measure E)] id := by
    filter_upwards [reconstruct_intrinsicMap_ae μ] with x hx
    simpa only [Function.comp_apply, id_eq] using hx
  rw [Measure.map_congr hcomp, Measure.map_id]

theorem affineSupport_intrinsicMeasure (μ : ProbabilityMeasure E) :
    affineSupport (intrinsicMeasure μ) = ⊤ := by
  let ν := intrinsicMeasure μ
  let A := (affineSupport ν).map (reconstruct μ).toAffineMap
  have hA : IsClosed (A : Set E) := A.closed_of_finiteDimensional
  have hfull : ∀ᵐ x ∂(μ : Measure E), x ∈ A := by
    rw [← (measurePreserving_reconstruct μ).map_eq]
    apply (ae_map_iff (measurable_reconstruct μ).aemeasurable hA.measurableSet).2
    filter_upwards [ae_mem_affineSupport ν] with v hv
    exact ⟨v, hv, rfl⟩
  have hle : affineSupport μ ≤ A := affineSupport_le_of_ae_mem μ A hA hfull
  apply top_unique
  intro v _
  have hv : reconstruct μ v ∈ affineSupport μ := (coordinateEquiv μ v).property
  obtain ⟨w, hw, heq⟩ := hle hv
  exact (reconstruct μ).injective heq ▸ hw

end IntrinsicMeasurePreserving

end Coordinates

end FunctionalInequalities.Probability
