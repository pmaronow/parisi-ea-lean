-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC025

open SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.GC MeasureTheory Set Finset ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

theorem integral_mem_of_isProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (g : Ω → ℝ) (C : ℝ) (h0 : ∀ y, 0 ≤ g y) (hC : ∀ y, g y ≤ C) :
    0 ≤ ∫ y, g y ∂P ∧ ∫ y, g y ∂P ≤ C := by
  refine ⟨integral_nonneg h0, ?_⟩
  calc ∫ y, g y ∂P ≤ ∫ _y, C ∂P :=
        integral_mono_of_nonneg (ae_of_all _ h0) (integrable_const C) (ae_of_all _ hC)
    _ = C := by simp

theorem gridHistoryMean_const_mul {V : Type} [Fintype V] (bonds : Bond V → ℝ) (c : ℝ)
    (ν : OrderParameter) (tail : List ℝ) (k : ℝ) (f : (V → ℝ) → ℝ) (earlier : List ℝ)
    (x : V → ℝ) :
    gridHistoryMean bonds c ν tail (fun y ↦ k * f y) earlier x =
      k * gridHistoryMean bonds c ν tail f earlier x := by
  induction earlier generalizing x with
  | nil => simp [gridHistoryMean]
  | cons a l ih =>
    cases l with
    | nil => simp [gridHistoryMean]
    | cons r rest =>
      have hfun : gridHistoryMean bonds c ν tail (fun y ↦ k * f y) (r :: rest) =
          fun y ↦ k * gridHistoryMean bonds c ν tail f (r :: rest) y :=
        funext ih
      show tiltedGridStep bonds c ν a r (rest ++ tail) x
          (gridHistoryMean bonds c ν tail (fun y ↦ k * f y) (r :: rest)) =
        k * tiltedGridStep bonds c ν a r (rest ++ tail) x
          (gridHistoryMean bonds c ν tail f (r :: rest))
      rw [hfun]
      unfold tiltedGridStep gridHeat
      simp only
      rw [← integral_const_mul]
      congr 1
      funext z
      ring

theorem replica_site_sum {V : Type} [Fintype V] (w : Config V → ℝ) (n : ℝ) :
    ∑ σ, ∑ τ, w σ * w τ * ((∑ i, gridSiteOverlap σ τ i) / n) =
      (∑ i, (∑ σ, w σ * spin σ i) ^ 2) / n := by
  have h1 : ∀ σ τ, w σ * w τ * ((∑ i, gridSiteOverlap σ τ i) / n) =
      ∑ i, (w σ * spin σ i) * (w τ * spin τ i) / n := by
    intro σ τ
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold gridSiteOverlap
    ring
  have hswap : ∀ F : Config V → Config V → V → ℝ,
      ∑ σ, ∑ τ, ∑ i, F σ τ i = ∑ i, ∑ σ, ∑ τ, F σ τ i := by
    intro F
    calc ∑ σ, ∑ τ, ∑ i, F σ τ i = ∑ σ, ∑ i, ∑ τ, F σ τ i :=
          Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ σ, ∑ τ, F σ τ i := Finset.sum_comm
  simp only [h1]
  rw [hswap]
  simp only [sq, Finset.sum_mul_sum, Finset.sum_div]

theorem replica_pointwise {V : Type} [Fintype V] (p : Trial V) (hF : ContinuationFacts p)
    (hmag : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b y i,
      p.magnetization b s y i = p.continuation b s y (fun σ ↦ spin σ i))
    (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (b : Bond V → ℝ) (x : V → ℝ) :
    ∑ σ, ∑ τ, p.continuation b q x (fun ρ ↦ if ρ = σ then 1 else 0) *
        p.continuation b q x (fun ρ ↦ if ρ = τ then 1 else 0) *
          ((∑ i, gridSiteOverlap σ τ i) / (Fintype.card V : ℝ)) =
      (∑ i, (p.magnetization b q x i) ^ 2) / (Fintype.card V : ℝ) := by
  rw [replica_site_sum (fun σ ↦ p.continuation b q x (fun ρ ↦ if ρ = σ then 1 else 0))]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw : ∑ σ, p.continuation b q x (fun ρ ↦ if ρ = σ then 1 else 0) * spin σ i =
      p.magnetization b q x i := by
    rw [hmag q hq b x i, hF.expectation q hq b x (fun σ ↦ spin σ i)]
    rfl
  rw [hw]

theorem main : SpinGlass.BP.GC.ReplicaOverlap := by
  unfold SpinGlass.BP.GC.ReplicaOverlap
  intro hK _hA hH V _ p hp hF hmag q hq
  have hn : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hp.1
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hV := hK.2.2 V p hp
  have hbd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b y i, |p.magnetization b r y i| ≤ 1 :=
    hV.2.2.2.2.2.2.2.1
  have hcont : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b : Bond V → ℝ,
      Continuous (fun y : V → ℝ ↦ p.magnetization b r y) := by
    intro r hr b
    have h := hV.2.2.2.2.2.2.2.2.1
    have hmap : Continuous (fun y : V → ℝ ↦ ((r, (b, y)) : ℝ × ((Bond V → ℝ) × (V → ℝ)))) := by
      fun_prop
    have hmaps : MapsTo (fun y : V → ℝ ↦ ((r, (b, y)) : ℝ × ((Bond V → ℝ) × (V → ℝ))))
        univ (Icc (0 : ℝ) 1 ×ˢ univ) :=
      fun y _ ↦ ⟨hr, mem_univ _⟩
    have h' := h.comp hmap.continuousOn hmaps
    have h'' : ContinuousOn (fun y : V → ℝ ↦ p.magnetization b r y) univ := h'.snd.fst
    exact continuousOn_univ.mp h''
  have hmeas : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b : Bond V → ℝ,
      Measurable (fun y : V → ℝ ↦ ∑ i, (p.magnetization b r y i) ^ 2) := by
    intro r hr b
    exact (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp (hcont r hr b)).pow 2).measurable
  have hP : ∀ b x, IsProbabilityMeasure (p.transitionLaw b 0 q x) := fun b x ↦
    ((hV.1 0 ⟨le_refl _, zero_le_one⟩ q hq).2 b x).1
  have hT : ∀ b x (g : (V → ℝ) → ℝ), Measurable g → (∃ C : ℝ, ∀ y, |g y| ≤ C) →
      p.transition b 0 q x g = ∫ y, g y ∂(p.transitionLaw b 0 q x) := fun b x g hg hb ↦
    (((hV.1 0 ⟨le_refl _, zero_le_one⟩ q hq).2 b x).2 g hg hb).2
  have hTb : ∀ b x, 0 ≤ p.transition b 0 q x (fun y ↦ ∑ i, (p.magnetization b q y i) ^ 2) ∧
      p.transition b 0 q x (fun y ↦ ∑ i, (p.magnetization b q y i) ^ 2) ≤
        (Fintype.card V : ℝ) := by
    intro b x
    have hg0 : ∀ y, 0 ≤ ∑ i, (p.magnetization b q y i) ^ 2 :=
      fun y ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hgle : ∀ y, ∑ i, (p.magnetization b q y i) ^ 2 ≤ (Fintype.card V : ℝ) := by
      intro y
      calc ∑ i, (p.magnetization b q y i) ^ 2 ≤ ∑ _i : V, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ (sq_le_one_iff_abs_le_one _).mpr (hbd q hq b y i)
        _ = (Fintype.card V : ℝ) := by simp
    have := hP b x
    rw [hT b x _ (hmeas q hq b) ⟨(Fintype.card V : ℝ), fun y ↦ by
      rw [abs_of_nonneg (hg0 y)]; exact hgle y⟩]
    exact integral_mem_of_isProbability _ _ _ hg0 hgle
  have hA : 0 ≤ p.expectAt q (fun b x ↦ ∑ i, (p.magnetization b q x i) ^ 2) ∧
      p.expectAt q (fun b x ↦ ∑ i, (p.magnetization b q x i) ^ 2) ≤
        (Fintype.card V : ℝ) := by
    rw [hH V p hp q hq]
    unfold initialExpectation
    have : IsProbabilityMeasure (gridDisorderLaw p.variances.1 p.variances.2.2) := by
      unfold gridDisorderLaw
      infer_instance
    exact integral_mem_of_isProbability _ _ _ (fun ω ↦ (hTb _ _).1)
      (fun ω ↦ (hTb _ _).2)
  have hmean : p.meanOverlap q =
      p.expectAt q (fun b x ↦ ∑ i, (p.magnetization b q x i) ^ 2) / Fintype.card V := by
    have hpt : ∀ ω : Disorder V,
        gridHistoryMean (fun e ↦ ω (.inl e)) p.variances.2.1 p.law (p.tailAt q)
          (fun x ↦ ∑ σ, ∑ τ, p.continuation (fun e ↦ ω (.inl e)) q x
              (fun ρ ↦ if ρ = σ then 1 else 0) *
            p.continuation (fun e ↦ ω (.inl e)) q x (fun ρ ↦ if ρ = τ then 1 else 0) *
              ((∑ i, gridSiteOverlap σ τ i) / (Fintype.card V : ℝ)))
          (p.levels.filter (fun r ↦ r < q) ++ [q]) (fieldValue ω) =
        gridHistoryMean (fun e ↦ ω (.inl e)) p.variances.2.1 p.law (p.tailAt q)
          (fun x ↦ ∑ i, (p.magnetization (fun e ↦ ω (.inl e)) q x i) ^ 2)
          (p.levels.filter (fun r ↦ r < q) ++ [q]) (fieldValue ω) / Fintype.card V := by
      intro ω
      have hfun : (fun x ↦ ∑ σ, ∑ τ, p.continuation (fun e ↦ ω (.inl e)) q x
              (fun ρ ↦ if ρ = σ then 1 else 0) *
            p.continuation (fun e ↦ ω (.inl e)) q x (fun ρ ↦ if ρ = τ then 1 else 0) *
              ((∑ i, gridSiteOverlap σ τ i) / (Fintype.card V : ℝ))) =
          fun x ↦ (1 / (Fintype.card V : ℝ)) *
            ∑ i, (p.magnetization (fun e ↦ ω (.inl e)) q x i) ^ 2 := by
        funext x
        rw [replica_pointwise p hF hmag q hq _ x]
        ring
      rw [hfun, gridHistoryMean_const_mul]
      ring
    unfold Trial.meanOverlap gridOverlapMean finiteGridReplicaMean
    unfold Trial.expectAt
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ hpt)
  refine ⟨hmean, ?_⟩
  rw [hmean]
  exact ⟨div_nonneg hA.1 hnpos.le, div_le_one_of_le₀ hA.2 hnpos.le⟩

end

end SpinGlass.W.GC025
