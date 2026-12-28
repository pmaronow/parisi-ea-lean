-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS014

open MeasureTheory ProbabilityTheory Filter Set Topology
open SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.GS
open scoped BigOperators Classical

noncomputable section

theorem transition_self_eq {V : Type} [Fintype V] (p : Trial V) (b : Bond V → ℝ) (q : ℝ)
    (x : V → ℝ) (F : (V → ℝ) → ℝ) : p.transition b q q x F = F x := by
  unfold Trial.transition Trial.segment
  simp only [↓reduceIte]
  rfl

theorem expectAt_zero_eq (hHist : InitialHistoryFormula) {V : Type} [Fintype V] (p : Trial V)
    (hp : p.Valid) (g : (Bond V → ℝ) → (V → ℝ) → ℝ) :
    p.expectAt 0 g = ∫ ω, g (fun e ↦ ω (Sum.inl e)) (fieldValue ω)
      ∂gridDisorderLaw p.variances.1 p.variances.2.2 := by
  rw [hHist V p hp 0 (left_mem_Icc.2 zero_le_one) g]
  simp only [transition_self_eq]

theorem le_one_of_mem_of_getLast : ∀ (L : List ℝ), L.Pairwise (· < ·) → L.getLast? = some 1 →
    ∀ x ∈ L, x ≤ 1
  | [], _, h1, _, hx => by simp at hx
  | [a], _, h1, x, hx => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h1
    simp only [List.mem_singleton] at hx
    rw [hx, h1]
  | a :: b :: t, hp, h1, x, hx => by
    have hp' := List.pairwise_cons.1 hp
    have h1' : (b :: t).getLast? = some 1 := by simpa using h1
    rcases List.mem_cons.1 hx with rfl | hx'
    · have hb := le_one_of_mem_of_getLast (b :: t) hp'.2 h1' b (by simp)
      have hab := hp'.1 b (by simp)
      linarith
    · exact le_one_of_mem_of_getLast (b :: t) hp'.2 h1' x hx'

theorem exists_first_cell (L : List ℝ) (h0 : L.head? = some 0) (h1 : L.getLast? = some 1)
    (hp : L.Pairwise (· < ·)) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ ∀ r ∈ L, r ∉ Ioo (0 : ℝ) u := by
  cases L with
  | nil => simp at h0
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    cases t with
    | nil => simp at h1
    | cons b t' =>
      have hp' := List.pairwise_cons.1 hp
      have hb : 0 < b := hp'.1 b (by simp)
      have hb1 : b ≤ 1 := le_one_of_mem_of_getLast (b :: t') hp'.2
        (by simpa using h1) b (by simp)
      refine ⟨b, hb, hb1, ?_⟩
      intro r hr hrI
      rcases List.mem_cons.1 hr with hr0 | hr'
      · subst hr0
        exact lt_irrefl _ hrI.1
      · rcases List.mem_cons.1 hr' with hrb | hr''
        · subst hrb
          exact lt_irrefl _ hrI.2
        · have hlt := (List.pairwise_cons.1 hp'.2).1 r hr''
          linarith [hrI.2]

theorem hasDerivWithinAt_integral_of_slope {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (F : ℝ → Ω → ℝ) (D : Ω → ℝ) (C : ℝ)
    (hint : ∀ θ ∈ Icc (0 : ℝ) 1, Integrable (F θ) μ)
    (hder : ∀ ω, HasDerivWithinAt (fun θ ↦ F θ ω) (D ω) (Icc (0 : ℝ) 1) 0)
    (hlip : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ ω, |F θ ω - F 0 ω| ≤ C * |θ|) :
    HasDerivWithinAt (fun θ ↦ ∫ ω, F θ ω ∂μ) (∫ ω, D ω ∂μ) (Icc (0 : ℝ) 1) 0 := by
  have h0 : Integrable (F 0) μ := hint 0 ⟨le_rfl, zero_le_one⟩
  have key : Tendsto (fun θ ↦ ∫ ω, (F θ ω - F 0 ω) / (θ - 0) ∂μ)
      (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 (∫ ω, D ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_
      (integrable_const C) ?_
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hm := AEStronglyMeasurable.mul_const
        (AEStronglyMeasurable.sub (hint θ hθ.1).aestronglyMeasurable h0.aestronglyMeasurable)
        (θ - 0)⁻¹
      simpa only [div_eq_mul_inv, Pi.sub_apply] using hm
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      refine ae_of_all _ fun ω ↦ ?_
      have hne : θ ≠ 0 := by simpa using hθ.2
      rw [Real.norm_eq_abs, sub_zero, abs_div, div_le_iff₀ (abs_pos.2 hne)]
      exact hlip θ hθ.1 ω
    · refine ae_of_all _ fun ω ↦ ?_
      have hs := hasDerivWithinAt_iff_tendsto_slope.1 (hder ω)
      refine Tendsto.congr (fun θ ↦ ?_) hs
      rw [slope_def_field]
  refine hasDerivWithinAt_iff_tendsto_slope.2 ?_
  refine Tendsto.congr' ?_ key
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  rw [slope_def_field, integral_div, integral_sub (hint θ hθ.1) h0]

theorem main : SpinGlass.BP.GS.AveragedInitialVariation := by
  unfold SpinGlass.BP.GS.AveragedInitialVariation
  intro hK hMix hReg hHist V _ p hp η hη
  unfold GridKernel at hK
  have hgrid : IsTrialGrid p.law p.levels := hp.2.2
  obtain ⟨u, hu0, hu1, hu⟩ := exists_first_cell p.levels hgrid.1 hgrid.2.1 hgrid.2.2.1
  have hcell : p.IsCell 0 u := ⟨le_rfl, hu0, hu1, hu⟩
  have hmixGrid : ∀ θ ∈ Icc (0 : ℝ) 1, IsTrialGrid (mix p.law η θ) p.levels := fun θ hθ ↦
    ((hMix p.law η p.levels hgrid hη).2.2 θ hθ).1
  have hvalid : ∀ θ ∈ Icc (0 : ℝ) 1, (mixtureTrial p η θ).Valid := fun θ hθ ↦
    ⟨hp.1, hp.2.1, hmixGrid θ hθ⟩
  have hfin : IsFiniteMeasure (gridDisorderLaw p.variances.1 p.variances.2.2) := by
    unfold gridDisorderLaw
    infer_instance
  have hint : ∀ θ ∈ Icc (0 : ℝ) 1, Integrable (fun ω : Disorder V ↦
      (mixtureTrial p η θ).potential (fun e ↦ ω (Sum.inl e)) 0 (fieldValue ω))
      (gridDisorderLaw p.variances.1 p.variances.2.2) := by
    intro θ hθ
    exact (hK.2.2 V (mixtureTrial p η θ) (hvalid θ hθ)).2.2.2.2.2.2.2.2.2.2.2.1 0
      ⟨le_rfl, zero_le_one⟩
  obtain ⟨-, -, C, hC⟩ := hReg hK V p hp η hη 0 u hcell

  have hlipAll : ∀ (b : Bond V → ℝ) (x : V → ℝ) (θ : ℝ), θ ∈ Icc (0 : ℝ) 1 →
      DifferentiableWithinAt ℝ (fun s ↦ (mixtureTrial p η s).potential b 0 x) (Icc 0 1) θ ∧
      |derivWithin (fun s ↦ (mixtureTrial p η s).potential b 0 x) (Icc 0 1) θ| ≤ C :=
    fun b x θ hθ ↦ hC 0 ⟨le_rfl, hu0.le⟩ b x θ hθ
  have hlip : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ ω : Disorder V,
      |(mixtureTrial p η θ).potential (fun e ↦ ω (Sum.inl e)) 0 (fieldValue ω) -
        (mixtureTrial p η 0).potential (fun e ↦ ω (Sum.inl e)) 0 (fieldValue ω)| ≤ C * |θ| := by
    intro θ hθ ω
    have h := Convex.norm_image_sub_le_of_norm_derivWithin_le
      (f := fun s ↦ (mixtureTrial p η s).potential (fun e ↦ ω (Sum.inl e)) 0 (fieldValue ω))
      (s := Icc (0 : ℝ) 1) (C := C)
      (fun s hs ↦ (hlipAll _ _ s hs).1)
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact (hlipAll _ _ s hs).2)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ hθ
    simpa only [Real.norm_eq_abs, sub_zero] using h
  have hder : ∀ ω : Disorder V, HasDerivWithinAt
      (fun θ ↦ (mixtureTrial p η θ).potential (fun e ↦ ω (Sum.inl e)) 0 (fieldValue ω))
      (massDirection p η (fun e ↦ ω (Sum.inl e)) 0 (fieldValue ω)) (Icc (0 : ℝ) 1) 0 :=
    fun ω ↦ (hlipAll _ _ 0 ⟨le_rfl, zero_le_one⟩).1.hasDerivWithinAt
  have hcore := hasDerivWithinAt_integral_of_slope
    (μ := gridDisorderLaw p.variances.1 p.variances.2.2)
    (fun θ ω ↦ (mixtureTrial p η θ).potential (fun e ↦ ω (Sum.inl e)) 0 (fieldValue ω))
    (fun ω ↦ massDirection p η (fun e ↦ ω (Sum.inl e)) 0 (fieldValue ω)) C hint hder hlip
  simp only [expectAt_zero_eq hHist p hp]
  exact hcore.div_const _

end
end SpinGlass.W.GS014
