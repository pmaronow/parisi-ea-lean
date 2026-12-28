-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Parisi.Vendor.Scalar.SKMB.StochasticCalculus.FubiniLift
public import Parisi.Vendor.Scalar.SKMB.StochasticCalculus.WienerIntegral
public import Mathlib.Probability.Process.Predictable

set_option autoImplicit false

@[expose] public section

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9

noncomputable section

namespace StochasticCalculus

variable {W : Type*}
   [MeasurableSpace W]

  {P : Measure W} [IsProbabilityMeasure P]
  {B : ℝ≥0 → W → ℝ}

abbrev TimeProcessL2 (P : Measure W) :=
  Lp ℝ 2 (nonnegativeLebesgueMeasure.prod P)

theorem memLp_timeSection_ae (U : TimeProcessL2 P) :
    ∀ᵐ t ∂nonnegativeLebesgueMeasure, MemLp (fun ω ↦ U (t, ω)) 2 P := by
  have hmeas := (Lp.memLp U).aestronglyMeasurable.prodMk_left
  have hint := (Lp.memLp U).integrable_sq.prod_right_ae
  filter_upwards [hmeas, hint] with t hmt hit
  exact (memLp_two_iff_integrable_sq hmt).2 hit

abbrev PredictableProcessL2 (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) (P : Measure W) :=
  lpMeas ℝ ℝ 𝓕.predictable 2 (nonnegativeLebesgueMeasure.prod P)

theorem predictable_le_prod (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) :
    𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × W)) := by
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    exact (measurableSet_singleton (0 : ℝ≥0)).prod (𝓕.le 0 A hA)
  · intro t A hA
    exact measurableSet_Ioi.prod (𝓕.le t A hA)

omit
     [IsProbabilityMeasure P]  in

theorem measurable_fst_predictable (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) :
    @Measurable (ℝ≥0 × W) ℝ≥0 𝓕.predictable inferInstance Prod.fst := by
  apply measurable_of_Iic
  intro t
  have hset : Prod.fst ⁻¹' Set.Iic t =
      ({0} ×ˢ (Set.univ : Set W)) ∪ (Set.Ioc 0 t ×ˢ Set.univ) := by
    ext ⟨s, w⟩
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_univ, and_true]
    constructor
    · intro hst
      rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s) with hs | hs
      · exact Or.inl hs.symm
      · exact Or.inr ⟨hs, hst⟩
    · rintro (hs | hs)
      · subst s
        exact (zero_le : (0 : ℝ≥0) ≤ t)
      · exact hs.2
  rw [hset]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ)

noncomputable def deterministicTimeEmbedding :
    Lp ℝ 2 nonnegativeLebesgueMeasure →ₗᵢ[ℝ] TimeProcessL2 P :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst

theorem deterministicTimeEmbedding_aestronglyMeasurable
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›)
    (f : Lp ℝ 2 nonnegativeLebesgueMeasure) :
    AEStronglyMeasurable[𝓕.predictable]
      (deterministicTimeEmbedding (P := P) f : (ℝ≥0 × W) → ℝ)
      (nonnegativeLebesgueMeasure.prod P) := by
  have hcomp : StronglyMeasurable[𝓕.predictable]
      ((f : ℝ≥0 → ℝ) ∘ Prod.fst) :=
    (Lp.stronglyMeasurable f).comp_measurable (measurable_fst_predictable 𝓕)
  exact hcomp.aestronglyMeasurable.congr
    (Lp.coeFn_compMeasurePreserving f measurePreserving_fst).symm

noncomputable def deterministicPredictableEmbedding
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) :
    Lp ℝ 2 nonnegativeLebesgueMeasure →ₗᵢ[ℝ] PredictableProcessL2 𝓕 P where
  toFun f := ⟨deterministicTimeEmbedding (P := P) f,
    deterministicTimeEmbedding_aestronglyMeasurable 𝓕 f⟩
  map_add' f g := Subtype.ext (map_add (deterministicTimeEmbedding (P := P)) f g)
  map_smul' c f := Subtype.ext (map_smul (deterministicTimeEmbedding (P := P)) c f)
  norm_map' f := (deterministicTimeEmbedding (P := P)).norm_map f

theorem deterministicPredictableEmbedding_coeFn
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›)
    (f : Lp ℝ 2 nonnegativeLebesgueMeasure) :
    (deterministicPredictableEmbedding (P := P) 𝓕 f : (ℝ≥0 × W) → ℝ) =ᵐ[
      nonnegativeLebesgueMeasure.prod P] (f : ℝ≥0 → ℝ) ∘ Prod.fst :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_fst

noncomputable def elementaryRepresentative (_𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›)
    (a b : ℝ≥0) (Z : W → ℝ) (p : ℝ≥0 × W) : ℝ :=
  if p.1 ∈ Set.Ioc a b then Z p.2 else 0

theorem stronglyMeasurable_elementaryRepresentative
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) (a b : ℝ≥0)
    {Z : W → ℝ} (hZ : StronglyMeasurable[𝓕 a] Z) :
    StronglyMeasurable[𝓕.predictable] (elementaryRepresentative 𝓕 a b Z) := by
  apply Measurable.stronglyMeasurable
  apply measurable_of_Iic
  intro c
  by_cases hc : 0 ≤ c
  · have hset : elementaryRepresentative 𝓕 a b Z ⁻¹' Set.Iic c =
        (Set.Ioc a b ×ˢ (Z ⁻¹' Set.Ioi c))ᶜ := by
      ext p
      by_cases hp : p.1 ∈ Set.Ioc a b
      · simp only [Set.mem_preimage, elementaryRepresentative, hp, ↓reduceIte,
          Set.mem_Iic, Set.mem_compl_iff, Set.mem_prod, Set.mem_Ioi, true_and, not_lt]
      · simp only [Set.mem_preimage, elementaryRepresentative, hp, ↓reduceIte,
          Set.mem_Iic, hc, Set.mem_compl_iff, Set.mem_prod, Set.mem_Ioi,
          false_and, not_false_eq_true]
    rw [hset]
    exact (measurableSet_predictable_Ioc_prod a b
      (hZ.measurable measurableSet_Ioi)).compl
  · have hc' : c < 0 := lt_of_not_ge hc
    have hset : elementaryRepresentative 𝓕 a b Z ⁻¹' Set.Iic c =
        Set.Ioc a b ×ˢ (Z ⁻¹' Set.Iic c) := by
      ext p
      by_cases hp : p.1 ∈ Set.Ioc a b
      · simp only [Set.mem_preimage, elementaryRepresentative, hp, ↓reduceIte,
          Set.mem_Iic, Set.mem_prod, true_and]
      · simp only [Set.mem_preimage, elementaryRepresentative, hp, ↓reduceIte,
          Set.mem_Iic, Set.mem_prod, false_and, iff_false, not_le, hc']
    rw [hset]
    exact measurableSet_predictable_Ioc_prod a b (hZ.measurable measurableSet_Iic)

noncomputable def iocIndicator (a b : ℝ≥0) :
    Lp ℝ 2 nonnegativeLebesgueMeasure :=
  indicatorConstLp 2 measurableSet_Ioc
    (nonnegativeLebesgueMeasure_Ioc_ne_top a b) (1 : ℝ)

noncomputable def elementaryPredictable [SFinite P]
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) (a b : ℝ≥0)
    (Z : lpMeas ℝ ℝ (𝓕 a) 2 P) : PredictableProcessL2 𝓕 P := by
  let hZ : AEStronglyMeasurable[𝓕 a] (Z : W → ℝ) P :=
    lpMeas.aestronglyMeasurable Z
  let Zm : W → ℝ := hZ.mk (Z : W → ℝ)
  let H : ℝ≥0 × W → ℝ := elementaryRepresentative 𝓕 a b Zm
  let V : Lp ℝ 2 (nonnegativeLebesgueMeasure.prod P) :=
    tensor (iocIndicator a b) (Z : Lp ℝ 2 P)
  have hV : (V : ℝ≥0 × W → ℝ) =ᵐ[nonnegativeLebesgueMeasure.prod P] H := by
    have hg : ∀ᵐ p : ℝ≥0 × W ∂nonnegativeLebesgueMeasure.prod P,
        (iocIndicator a b : ℝ≥0 → ℝ) p.1 =
          (Set.Ioc a b).indicator (1 : ℝ≥0 → ℝ) p.1 :=
      Measure.quasiMeasurePreserving_fst.ae_eq_comp
        (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
          (hμs := nonnegativeLebesgueMeasure_Ioc_ne_top a b) (c := (1 : ℝ)))
    have hZm : ∀ᵐ p : ℝ≥0 × W ∂nonnegativeLebesgueMeasure.prod P,
        (Z : W → ℝ) p.2 = Zm p.2 :=
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hZ.ae_eq_mk
    filter_upwards [coeFn_tensor (iocIndicator a b) (Z : Lp ℝ 2 P), hg, hZm]
      with p hp hg' hZm'
    rw [hp, hg', hZm']
    by_cases ht : p.1 ∈ Set.Ioc a b <;>
      simp [H, elementaryRepresentative, ht]
  exact ⟨V,
    (stronglyMeasurable_elementaryRepresentative 𝓕 a b hZ.stronglyMeasurable_mk)
      |>.aestronglyMeasurable.congr hV.symm⟩

omit
     [IsProbabilityMeasure P]  in

theorem elementaryPredictable_coeLp [SFinite P]
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) (a b : ℝ≥0)
    (Z : lpMeas ℝ ℝ (𝓕 a) 2 P) :
    (elementaryPredictable 𝓕 a b Z : TimeProcessL2 P) =
      tensor (iocIndicator a b) (Z : RandomL2 P) := rfl

omit
     [IsProbabilityMeasure P]  in

theorem elementaryPredictable_coeFn [SFinite P]
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) (a b : ℝ≥0)
    (Z : lpMeas ℝ ℝ (𝓕 a) 2 P) :
    (elementaryPredictable 𝓕 a b Z : ℝ≥0 × W → ℝ) =ᵐ[
      nonnegativeLebesgueMeasure.prod P]
      fun p => if p.1 ∈ Set.Ioc a b then (Z : W → ℝ) p.2 else 0 := by
  change (tensor (iocIndicator a b) (Z : Lp ℝ 2 P) : ℝ≥0 × W → ℝ) =ᵐ[_] _
  have hg : ∀ᵐ p : ℝ≥0 × W ∂nonnegativeLebesgueMeasure.prod P,
      (iocIndicator a b : ℝ≥0 → ℝ) p.1 =
        (Set.Ioc a b).indicator (1 : ℝ≥0 → ℝ) p.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
        (hμs := nonnegativeLebesgueMeasure_Ioc_ne_top a b) (c := (1 : ℝ)))
  filter_upwards [coeFn_tensor (iocIndicator a b) (Z : Lp ℝ 2 P), hg]
    with p hp hg'
  rw [hp, hg']
  by_cases ht : p.1 ∈ Set.Ioc a b <;> simp [ht]

noncomputable def adaptedOne
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) (a : ℝ≥0) :
    lpMeas ℝ ℝ (𝓕 a) 2 P :=
  ⟨Lp.const 2 P (1 : ℝ),
    aestronglyMeasurable_const.congr (Lp.coeFn_const 2 P (1 : ℝ)).symm⟩

theorem elementaryPredictable_adaptedOne
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) (t : ℝ≥0) :
    elementaryPredictable (P := P) 𝓕 0 t (adaptedOne (P := P) 𝓕 0) =
      deterministicPredictableEmbedding 𝓕 (intervalIndicator t) := by
  apply Subtype.ext
  rw [elementaryPredictable_coeLp]
  apply Lp.ext
  have hOne : ∀ᵐ p : ℝ≥0 × W ∂nonnegativeLebesgueMeasure.prod P,
      (adaptedOne (P := P) 𝓕 0 : W → ℝ) p.2 = 1 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_const 2 P (1 : ℝ))
  filter_upwards [coeFn_tensor (iocIndicator 0 t)
      (adaptedOne (P := P) 𝓕 0 : RandomL2 P),
    hOne, deterministicPredictableEmbedding_coeFn 𝓕 (intervalIndicator t)]
      with p hp hOnep hdet
  rw [hp, hOnep, hdet, Function.comp_apply, mul_one]
  rfl

def predictableProjection (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) :
    TimeProcessL2 P →L[ℝ] PredictableProcessL2 𝓕 P :=
  condExpL2 ℝ ℝ (predictable_le_prod 𝓕)

theorem integral_predictableProjection_Ioc
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›)
    (U : TimeProcessL2 P) (a b : ℝ≥0) {A : Set W}
    (hA : MeasurableSet[𝓕 a] A) :
    ∫ t in Set.Ioc a b, ∫ ω in A,
        (predictableProjection 𝓕 U : (ℝ≥0 × W) → ℝ) (t, ω) ∂P
        ∂nonnegativeLebesgueMeasure =
      ∫ t in Set.Ioc a b, ∫ ω in A, U (t, ω) ∂P
        ∂nonnegativeLebesgueMeasure := by
  let μ := nonnegativeLebesgueMeasure.prod P
  have hrect : μ (Set.Ioc a b ×ˢ A) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne (measure_lt_top P A).ne
  have hQ := integrableOn_Lp_of_measure_ne_top
    (predictableProjection 𝓕 U : TimeProcessL2 P)
    fact_one_le_two_ennreal.elim hrect
  have hU := integrableOn_Lp_of_measure_ne_top
    U fact_one_le_two_ennreal.elim hrect
  rw [← setIntegral_prod _ hQ, ← setIntegral_prod _ hU]
  exact integral_condExpL2_eq (predictable_le_prod 𝓕) U
    (measurableSet_predictable_Ioc_prod a b hA) hrect

def filtrationCondExpL2 (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) (t : ℝ≥0) :
    RandomL2 P →L[ℝ] RandomL2 P :=
  (lpMeas ℝ ℝ (𝓕 t) 2 P).subtypeL.comp (condExpL2 ℝ ℝ (𝓕.le t))

theorem filtrationCondExpL2_ae_eq_condExp
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) (t : ℝ≥0) (F : RandomL2 P) :
    (filtrationCondExpL2 𝓕 t F : W → ℝ) =ᵐ[P] P[(F : W → ℝ) | 𝓕 t] := by
  simpa only [filtrationCondExpL2, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Lp.toLp_coeFn] using
    (Lp.memLp F).condExpL2_ae_eq_condExp (𝕜 := ℝ) (𝓕.le t)

omit
     [IsProbabilityMeasure P]  in

theorem norm_filtrationCondExpL2_le
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace W›) (t : ℝ≥0) (F : RandomL2 P) :
    ‖filtrationCondExpL2 𝓕 t F‖ ≤ ‖F‖ :=
  norm_condExpL2_coe_le (𝓕.le t) F

def expectationL2 (F : RandomL2 P) : RandomL2 P :=
  Lp.const 2 P (∫ ω, F ω ∂P)

end StochasticCalculus
