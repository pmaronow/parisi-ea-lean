-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.FunctionalInequalities.Energy.Euclidean.LipschitzApproximation.Approximation
public import Parisi.Vendor.BL.FunctionalInequalities.Energy.WeightedGradient.Basic
public import Parisi.Vendor.BL.FunctionalInequalities.Energy.Euclidean.WeakDerivative
public import Parisi.Vendor.BL.FunctionalInequalities.L2.MeanVariance
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff

namespace FunctionalInequalities.Energy.WeightedGradient

open FunctionalInequalities.Analysis.BakryEmery (continuous_gradient_of_contDiff)

open Energy.Euclidean

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [FiniteDimensional ℝ V]

  (ν : ProbabilityMeasure V) (B : V →L[ℝ] V)

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [FiniteDimensional ℝ V] in
omit [CompleteSpace V] in

theorem lipschitzWith_of_contDiff_hasCompactSupport {g : V → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) : ∃ K : NNReal, LipschitzWith K g := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_fderiv_of_hasCompactSupport (hg.of_le (mod_cast le_top)) hs
  refine ⟨⟨M, hM0⟩, lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by simp)) fun x ↦ ?_⟩
  change ‖fderiv ℝ g x‖ ≤ M
  exact hM x

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [FiniteDimensional ℝ V] in

theorem hasCompactSupport_apply {g : V → ℝ} (hs : HasCompactSupport g) :
    HasCompactSupport (apply B g) := by
  have h1 : HasCompactSupport (gradient g) := by
    change HasCompactSupport ((toDual ℝ V).symm ∘ fderiv ℝ g)
    exact (hs.fderiv ℝ).comp_left (map_zero _)
  exact h1.comp_left (map_zero B)

section CompactSmoothTests

omit [FiniteDimensional ℝ V]

theorem IsTest.of_contDiff_hasCompactSupport {g : V → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) : IsTest ν B g := by
  refine ⟨lipschitzWith_of_contDiff_hasCompactSupport hg hs, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hs
    exact MemLp.of_bound hg.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  · have hcont : Continuous (apply B g) :=
      B.continuous.comp (continuous_gradient_of_contDiff hg (by simp))
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (hasCompactSupport_apply B hs)
    exact MemLp.of_bound hcont.aestronglyMeasurable C (ae_of_all _ hC)

theorem memLp_of_contDiff_hasCompactSupport {g : V → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) : MemLp g 2 (ν : Measure V) :=
  (IsTest.of_contDiff_hasCompactSupport ν 0 hg hs).memLp

end CompactSmoothTests

def smoothCore : Submodule ℝ (Lp ℝ 2 (ν : Measure V)) where
  carrier := {f | ∃ (g : V → ℝ) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g),
    f = (memLp_of_contDiff_hasCompactSupport ν hg hs).toLp g}
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_⟩
    exact (MemLp.toLp_zero _).symm
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁, hs₁, rfl⟩ ⟨g₂, hg₂, hs₂, rfl⟩
    refine ⟨g₁ + g₂, hg₁.add hg₂, hs₁.add hs₂, ?_⟩
    exact (MemLp.toLp_add _ _).symm
  smul_mem' := by
    rintro c f ⟨g, hg, hs, hf⟩
    have hcs : HasCompactSupport (c • g) := by
      have heq : c • g = (fun _ ↦ c) * g := by
        funext x
        simp [smul_eq_mul]
      rw [heq]
      exact hs.mul_left
    refine ⟨c • g, hg.const_smul c, hcs, ?_⟩
    rw [hf]
    exact (MemLp.toLp_const_smul c _).symm

omit [FiniteDimensional ℝ V] in
theorem mem_smoothCore_iff (f : Lp ℝ 2 (ν : Measure V)) :
    f ∈ smoothCore ν ↔ ∃ (g : V → ℝ) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g),
      f = (memLp_of_contDiff_hasCompactSupport ν hg hs).toLp g :=
  Iff.rfl

theorem dense_smoothCore : Dense (smoothCore ν : Set (Lp ℝ 2 (ν : Measure V))) := by
  refine (Lp.dense_hasCompactSupport_contDiff (μ := (ν : Measure V)) (F := ℝ) (p := 2)
    (by simp)).mono ?_
  rintro f ⟨g, hfg, hs, hg⟩
  refine ⟨g, hg, hs, ?_⟩
  apply Lp.ext
  exact hfg.trans (memLp_of_contDiff_hasCompactSupport ν hg hs).coeFn_toLp.symm

def constantSmoothCore : Submodule ℝ (Lp ℝ 2 (ν : Measure V)) :=
  smoothCore ν ⊔ Submodule.span ℝ {L2.const ν 1}

omit [FiniteDimensional ℝ V] in
theorem smoothCore_le_constantSmoothCore : smoothCore ν ≤ constantSmoothCore ν :=
  le_sup_left

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [BorelSpace V]
    [SecondCountableTopology V] [FiniteDimensional ℝ V] in

theorem L2_const_eq_toLp (c : ℝ) :
    L2.const ν c = (memLp_const c : MemLp (fun _ : V ↦ c) 2 (ν : Measure V)).toLp _ := by
  apply Lp.ext
  exact (L2.const_coeFn ν c).trans (MemLp.coeFn_toLp _).symm

variable {m : Measure V} [m.IsAddHaarMeasure]

theorem smoothCore_le_domain_operator (hac : (ν : Measure V) ≪ m) :
    smoothCore ν ≤ (operator ν B hac).domain := by
  rintro f ⟨g, hg, hs, rfl⟩
  exact (mem_domain_operator_iff ν B hac _).mpr
    ⟨g, IsTest.of_contDiff_hasCompactSupport ν B hg hs, rfl⟩

theorem constantSmoothCore_le_domain_operator (hac : (ν : Measure V) ≪ m) :
    constantSmoothCore ν ≤ (operator ν B hac).domain := by
  refine sup_le (smoothCore_le_domain_operator ν B hac) ?_
  rw [Submodule.span_le, Set.singleton_subset_iff]
  change L2.const ν 1 ∈ (operator ν B hac).domain
  rw [L2_const_eq_toLp]
  exact toLp_mem_domain_operator ν B hac (IsTest.const 1)

theorem dense_domain_operator (hac : (ν : Measure V) ≪ m) :
    Dense ((operator ν B hac).domain : Set (Lp ℝ 2 (ν : Measure V))) :=
  (dense_smoothCore ν).mono (smoothCore_le_domain_operator ν B hac)

theorem exists_smoothCore_tendsto (hac : (ν : Measure V) ≪ m)
    (hfr : (ν : Measure V) (frontier (ν : Measure V).support) = 0)
    (f : (operator ν B hac).domain) :
    ∃ s : ℕ → smoothCore ν,
      Tendsto
        (fun n ↦
          ((s n : Lp ℝ 2 (ν : Measure V)),
            operator ν B hac ⟨s n, smoothCore_le_domain_operator ν B hac (s n).2⟩))
        atTop (𝓝 ((f : Lp ℝ 2 (ν : Measure V)), operator ν B hac f)) := by
  obtain ⟨g, h, hfg⟩ := (mem_domain_operator_iff ν B hac _).mp f.2
  obtain ⟨K, hK⟩ := h.1
  obtain ⟨gSeq, hprop, hconv, hconvB⟩ :=
    LipschitzApproximation.exists_smooth_weighted_L2 ν m hac B g hK.locallyLipschitz h.memLp
      h.memLp_apply
  have hmem :
    ∀ n,
      (memLp_of_contDiff_hasCompactSupport ν (hprop n).1 (hprop n).2.1).toLp (gSeq n) ∈
        smoothCore ν :=
    fun n ↦ ⟨gSeq n, (hprop n).1, (hprop n).2.1, rfl⟩
  refine ⟨fun n ↦ ⟨_, hmem n⟩, ?_⟩
  have htest : ∀ n, IsTest ν B (gSeq n) := fun n ↦
    IsTest.of_contDiff_hasCompactSupport ν B (hprop n).1 (hprop n).2.1
  have hT :
    ∀ n,
      operator ν B hac
          ⟨(memLp_of_contDiff_hasCompactSupport ν (hprop n).1 (hprop n).2.1).toLp (gSeq n),
            smoothCore_le_domain_operator ν B hac (hmem n)⟩ =
        (htest n).memLp_apply.toLp (apply B (gSeq n)) :=
    fun n ↦ operator_apply ν B hac hfr (htest n) _ rfl
  have hTf : operator ν B hac f = h.memLp_apply.toLp (apply B g) :=
    operator_apply ν B hac hfr h f.2 hfg
  refine Tendsto.prodMk_nhds ?_ ?_
  · rw [hfg, tendsto_iff_norm_sub_tendsto_zero]
    have h1 :
      ∀ n,
        ‖(memLp_of_contDiff_hasCompactSupport ν (hprop n).1 (hprop n).2.1).toLp (gSeq n) -
              h.memLp.toLp g‖ =
          (eLpNorm (fun x ↦ gSeq n x - g x) 2 (ν : Measure V)).toReal := by
      intro n
      rw [← MemLp.toLp_sub, Lp.norm_toLp]
      rfl
    simp_rw [h1]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    simpa [Function.comp_def] using this
  · simp only [hT, hTf]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 :
      ∀ n,
        ‖(htest n).memLp_apply.toLp (apply B (gSeq n)) - h.memLp_apply.toLp (apply B g)‖ =
          (eLpNorm (fun x ↦ B (gradient (gSeq n) x) - B (gradient g x)) 2
              (ν : Measure V)).toReal := by
      intro n
      rw [← MemLp.toLp_sub, Lp.norm_toLp]
      rfl
    simp_rw [h1]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconvB
    simpa [Function.comp_def] using this

theorem closure_domRestrict_smoothCore (hac : (ν : Measure V) ≪ m)
    (hfr : (ν : Measure V) (frontier (ν : Measure V).support) = 0)
    (hT : (operator ν B hac).IsClosable) :
    ((operator ν B hac).domRestrict (smoothCore ν)).closure =
      (operator ν B hac).closure :=
  Energy.IsClosable.closure_domRestrict_eq hT (smoothCore_le_domain_operator ν B hac)
    (exists_smoothCore_tendsto ν B hac hfr)

theorem closure_domRestrict_eq_of_smoothCore_le (hac : (ν : Measure V) ≪ m)
    (hfr : (ν : Measure V) (frontier (ν : Measure V).support) = 0)
    (hT : (operator ν B hac).IsClosable) {S : Submodule ℝ (Lp ℝ 2 (ν : Measure V))}
    (hS : smoothCore ν ≤ S) (hS' : S ≤ (operator ν B hac).domain) :
    ((operator ν B hac).domRestrict S).closure = (operator ν B hac).closure :=
  Energy.IsClosable.closure_domRestrict_eq_of_le hT hS hS'
    (closure_domRestrict_smoothCore ν B hac hfr hT)

end FunctionalInequalities.Energy.WeightedGradient
