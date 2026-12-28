-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGaussianSemigroup

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS013

open MeasureTheory Set SpinGlass.BP.GRID0 SpinGlass.BP.GS
open scoped BigOperators Classical ContDiff ENNReal

lemma cumulative_monotone (ν : OrderParameter) : Monotone (cumulative ν) := by
  intro a b hab
  unfold cumulative
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun s hs => le_trans hs hab)

lemma cumulative_const_of_cell {levels : List ℝ} {ν : OrderParameter}
    (hν : IsTrialGrid ν levels) {l u : ℝ} (hcell : ∀ s ∈ levels, s ∉ Ioo l u)
    {r : ℝ} (hlr : l ≤ r) (hru : r < u) : cumulative ν r = cumulative ν l := by
  apply cumulative_eq_of_no_mass_between ν l r hlr
  refine measure_mono_null (fun s (hs : l < (s : ℝ) ∧ (s : ℝ) ≤ r) => ?_)
    (ae_iff.mp hν.2.2.2)
  exact fun hmem => hcell _ hmem ⟨hs.1, hs.2.trans_lt hru⟩

lemma levels_le_one {ν : OrderParameter} {levels : List ℝ} (hν : IsTrialGrid ν levels) :
    ∀ s ∈ levels, s ≤ 1 := by
  obtain ⟨-, hlast, hpw, -⟩ := hν
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  rw [hys] at hpw ⊢
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact ((List.pairwise_append.mp hpw).2.2 s h 1 (List.mem_singleton_self 1)).le
  · rw [List.mem_singleton.mp h]

lemma exists_right_cell (L : List ℝ) (q : ℝ) (h1 : (1 : ℝ) ∈ L) (hq1 : q < 1) :
    ∃ u : ℝ, q < u ∧ u ≤ 1 ∧ ∀ r ∈ L, r ∉ Ioo q u := by
  classical
  let S := L.toFinset.filter (fun r => q < r)
  have h1S : (1 : ℝ) ∈ S := by simp [S, h1, hq1]
  have hne : S.Nonempty := ⟨1, h1S⟩
  refine ⟨S.min' hne, ?_, Finset.min'_le S 1 h1S, ?_⟩
  · have hm := Finset.min'_mem S hne
    simp only [S, Finset.mem_filter, List.mem_toFinset] at hm
    exact hm.2
  · intro r hr hrI
    have hrS : r ∈ S := by
      simp only [S, Finset.mem_filter, List.mem_toFinset]
      exact ⟨hr, hrI.1⟩
    exact absurd hrI.2 (not_lt.mpr (Finset.min'_le S r hrS))

lemma exists_left_cell (L : List ℝ) (q : ℝ) (h0 : (0 : ℝ) ∈ L) (hq0 : 0 < q) :
    ∃ l : ℝ, 0 ≤ l ∧ l < q ∧ ∀ r ∈ L, r ∉ Ioo l q := by
  classical
  let S := L.toFinset.filter (fun r => r < q)
  have h0S : (0 : ℝ) ∈ S := by simp [S, h0, hq0]
  have hne : S.Nonempty := ⟨0, h0S⟩
  refine ⟨S.max' hne, Finset.le_max' S 0 h0S, ?_, ?_⟩
  · have hm := Finset.max'_mem S hne
    simp only [S, Finset.mem_filter, List.mem_toFinset] at hm
    exact hm.2
  · intro r hr hrI
    have hrS : r ∈ S := by
      simp only [S, Finset.mem_filter, List.mem_toFinset]
      exact ⟨hr, hrI.2⟩
    exact absurd hrI.1 (not_lt.mpr (Finset.le_max' S r hrS))

lemma exists_cell {V : Type} (p : Trial V) (hp : IsTrialGrid p.law p.levels) (q : ℝ)
    (hq01 : q ∈ Icc (0 : ℝ) 1) :
    ∃ l u : ℝ, p.IsCell l u ∧ q ∈ Icc l u := by
  obtain ⟨hhead, hlast, -, -⟩ := hp
  have h0 : (0 : ℝ) ∈ p.levels := List.mem_of_mem_head? (by simp [hhead])
  have h1 : (1 : ℝ) ∈ p.levels := List.mem_of_getLast? hlast
  rcases lt_or_eq_of_le hq01.2 with hlt | heq
  · obtain ⟨u, hqu, hu1, hgap⟩ := exists_right_cell p.levels q h1 hlt
    exact ⟨q, u, ⟨hq01.1, hqu, hu1, hgap⟩, le_rfl, hqu.le⟩
  · obtain ⟨l, hl0, hlq, hgap⟩ := exists_left_cell p.levels q h0 (by rw [heq]; norm_num)
    refine ⟨l, q, ⟨hl0, hlq, heq ▸ le_rfl, hgap⟩, hlq.le, le_rfl⟩

lemma transitionLaw_self {V : Type} [Fintype V] (p : Trial V) (b : Bond V → ℝ) (q : ℝ)
    (x : V → ℝ) : p.transitionLaw b q q x = Measure.dirac x := by
  simp [Trial.transitionLaw, Trial.segment, transitionLawAlong]

lemma transition_eq_integral {V : Type} [Fintype V] (hK : GridKernel) (p : Trial V)
    (hp : p.Valid) {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1) (b : Bond V → ℝ)
    (x : V → ℝ) (f : (V → ℝ) → ℝ) (hf : Measurable f) (hC : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    p.transition b q r x f = ∫ y, f y ∂(p.transitionLaw b q r x) :=
  ((((hK.2.2 V p hp).1 q hq r hr).2 b x).2 f hf hC).2

lemma transition_self {V : Type} [Fintype V] (hK : GridKernel) (p : Trial V) (hp : p.Valid)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (b : Bond V → ℝ) (x : V → ℝ)
    (f : (V → ℝ) → ℝ) (hf : Measurable f) (hC : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    p.transition b q q x f = f x := by
  rw [transition_eq_integral hK p hp hq ⟨le_rfl, hq.2⟩ b x f hf hC, transitionLaw_self,
    integral_dirac]

lemma transition_const_mul {V : Type} [Fintype V] (hK : GridKernel) (p : Trial V)
    (hp : p.Valid) {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc q 1) (b : Bond V → ℝ)
    (x : V → ℝ) (c : ℝ) (S : (V → ℝ) → ℝ) (hS : Measurable S)
    (hSb : ∃ C : ℝ, ∀ y, |S y| ≤ C) :
    p.transition b q r x (fun y ↦ c * S y) = c * p.transition b q r x S := by
  obtain ⟨C, hC⟩ := hSb
  have hCS : ∃ C' : ℝ, ∀ y, |c * S y| ≤ C' :=
    ⟨|c| * C, fun y => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg c)⟩
  rw [transition_eq_integral hK p hp hq hr b x (fun y ↦ c * S y) (hS.const_mul c) hCS,
    transition_eq_integral hK p hp hq hr b x S hS ⟨C, hC⟩, integral_const_mul]

lemma magnetization_sq_measurable_bounded {V : Type} [Fintype V] (hK : GridKernel)
    (p : Trial V) (hp : p.Valid) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (b : Bond V → ℝ) :
    Measurable (fun y : V → ℝ ↦ ∑ i, (p.magnetization b q y i) ^ 2) ∧
      ∃ C : ℝ, ∀ y, |∑ i, (p.magnetization b q y i) ^ 2| ≤ C := by
  obtain ⟨-, -, -, -, -, -, -, c8, c9, -, -, -, -, -⟩ := hK.2.2 V p hp
  have hT := c9.comp_continuous (f := fun y : V → ℝ ↦ (q, (b, y)))
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    (fun y => ⟨hq, mem_univ _⟩)
  have hM : Continuous (fun y : V → ℝ ↦ p.magnetization b q y) :=
    (continuous_fst.comp continuous_snd).comp hT
  have hS : Continuous (fun y : V → ℝ ↦ ∑ i, (p.magnetization b q y i) ^ 2) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hM).pow 2
  refine ⟨hS.measurable, (Fintype.card V : ℝ), fun y => ?_⟩
  have h0 : 0 ≤ ∑ i, (p.magnetization b q y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [abs_of_nonneg h0]
  calc ∑ i, (p.magnetization b q y i) ^ 2 ≤ ∑ _i : V, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one _).mpr (c8 q hq b y i)
    _ = (Fintype.card V : ℝ) := by simp

lemma potential_one {V : Type} [Fintype V] (p : Trial V) (hlev : ∀ s ∈ p.levels, s ≤ 1)
    (bonds : Bond V → ℝ) (y : V → ℝ) :
    p.potential bonds 1 y = Real.log (finitePartition (Sum.elim bonds y)) := by
  have htail : p.tailAt 1 = [] := by
    unfold Trial.tailAt
    rw [List.filter_eq_nil_iff]
    intro r hr
    simpa using hlev r hr
  unfold Trial.potential
  rw [htail]
  rfl

theorem main : SpinGlass.BP.GS.ConditionalMassVariation := by
  intro hK hTel hReg V _ p hp η hη hlin q hq b x hcont
  dsimp only
  obtain ⟨-, -, -, -, -, -, -, -, -, -, c11, -, -, -⟩ := hK.2.2 V p hp

  obtain ⟨l0, u0, hcell0, hq0⟩ := exists_cell p hp.2.2 q hq
  obtain ⟨-, hcontM, C0, hC0⟩ := hReg hK V p hp η hη l0 u0 hcell0

  have hgap : IntervalIntegrable (fun r ↦ cumulative η r - cumulative p.law r) volume q 1 :=
    (cumulative_monotone η).intervalIntegrable.sub (cumulative_monotone p.law).intervalIntegrable
  have hsrc : IntervalIntegrable (fun r ↦ (cumulative η r - cumulative p.law r) *
      conditionalGradientEnergy p b q r x) volume q 1 :=
    hgap.mul_continuousOn (by rw [uIcc_of_le hq.2]; exact hcont)
  have hg : IntervalIntegrable (fun r ↦ -(p.variances.2.1 / 2) *
      ((cumulative η r - cumulative p.law r) * conditionalGradientEnergy p b q r x))
      volume q 1 := hsrc.const_mul _

  have hMeasq : Measurable (fun y : V → ℝ ↦ massDirection p η b q y) :=
    ((hcontM q hq0).comp (continuous_const.prodMk continuous_id)).measurable
  have hBq : ∃ C : ℝ, ∀ y, |massDirection p η b q y| ≤ C :=
    ⟨C0, fun y => (hC0 q hq0 b y 0 ⟨le_rfl, zero_le_one⟩).2⟩
  have hFq : p.transition b q q x (massDirection p η b q) = massDirection p η b q x :=
    transition_self hK p hp hq b x _ hMeasq hBq

  have hmd1 : ∀ y, massDirection p η b 1 y = 0 := by
    intro y
    unfold massDirection
    have hfun : (fun θ ↦ (mixtureTrial p η θ).potential b 1 y) =
        Function.const ℝ (Real.log (finitePartition (Sum.elim b y))) := by
      funext θ
      exact potential_one (mixtureTrial p η θ) (levels_le_one hp.2.2) b y
    rw [hfun]
    simp [derivWithin_const]
  have hF1 : p.transition b q 1 x (massDirection p η b 1) = 0 := by
    have hfun : massDirection p η b 1 = fun _ ↦ (0 : ℝ) := funext hmd1
    rw [hfun, transition_eq_integral hK p hp hq ⟨hq.2, le_rfl⟩ b x
      (fun _ : V → ℝ ↦ (0 : ℝ)) measurable_const ⟨0, fun y => by simp⟩]
    simp

  have key := hTel V p hp q hq 1 ⟨hq.2, le_rfl⟩
    (fun r ↦ p.transition b q r x (massDirection p η b r))
    (fun r ↦ -(p.variances.2.1 / 2) *
      ((cumulative η r - cumulative p.law r) * conditionalGradientEnergy p b q r x)) (by
      intro l u hcell hql hu1
      have hlu : l < u := hcell.2.1
      have hcellIcc : Icc l u ⊆ Icc q 1 := Icc_subset_Icc hql hu1
      have hd : ∀ r ∈ Icc l u, HasDerivWithinAt
          (fun r ↦ p.transition b q r x (massDirection p η b r))
          (p.transition b q r x (p.generator b (cumulative p.law l)
            (massDirection p η b) (massDirectionTime p η b l u) r))
          (Icc l u) r := by
        intro r hr
        have htest := ((hReg hK V p hp η hη l u hcell).1) b
        have h := c11 l u hcell q ⟨hq.1, hql.trans_lt hlu⟩ r
          (by rw [max_eq_right hql]; exact hr) (massDirection p η b)
          (massDirectionTime p η b l u) htest b x
        rw [max_eq_right hql] at h
        exact h
      have hint : ∀ r ∈ Ioo l u, HasDerivAt
          (fun r ↦ p.transition b q r x (massDirection p η b r))
          (-(p.variances.2.1 / 2) * ((cumulative η r - cumulative p.law r) *
            conditionalGradientEnergy p b q r x)) r := by
        intro r hr
        have hrI : r ∈ Icc l u := Ioo_subset_Icc_self hr
        have hD := (hd r hrI).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
        have hgen : p.generator b (cumulative p.law l) (massDirection p η b)
            (massDirectionTime p η b l u) r =
            fun y ↦ (-(p.variances.2.1 / 2) * (cumulative η l - cumulative p.law l)) *
              ∑ i, (p.magnetization b r y i) ^ 2 := by
          funext y
          exact hlin l u hcell r hrI b y
        have hqr : r ∈ Icc q 1 := ⟨hql.trans hr.1.le, hr.2.le.trans hu1⟩
        have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hq.1.trans hqr.1, hqr.2⟩
        obtain ⟨hSm, hSb⟩ := magnetization_sq_measurable_bounded hK p hp hr01 b
        rw [hgen, transition_const_mul hK p hp hq hqr b x _
          (fun y ↦ ∑ i, (p.magnetization b r y i) ^ 2) hSm hSb] at hD
        have e1 : cumulative η r = cumulative η l :=
          cumulative_const_of_cell hη hcell.2.2.2 hr.1.le hr.2
        have e2 : cumulative p.law r = cumulative p.law l :=
          cumulative_const_of_cell hp.2.2 hcell.2.2.2 hr.1.le hr.2
        rw [e1, e2]
        convert hD using 1
        unfold conditionalGradientEnergy
        ring
      have hsub : uIcc l u ⊆ uIcc q 1 := by
        rw [uIcc_of_le hlu.le, uIcc_of_le hq.2]
        exact hcellIcc
      refine ⟨fun r hr => (hd r hr).continuousWithinAt, hg.mono_set hsub, fun r hr => hint r hr⟩)
  obtain ⟨-, hintg⟩ := key
  simp only [hF1, hFq] at hintg
  rw [intervalIntegral.integral_const_mul] at hintg
  refine ⟨hsrc, ?_⟩
  have hU : HasDerivWithinAt (fun θ ↦ (mixtureTrial p η θ).potential b q x)
      (massDirection p η b q x) (Icc 0 1) 0 :=
    (hC0 q hq0 b x 0 ⟨le_rfl, zero_le_one⟩).1.hasDerivWithinAt
  have hval : massDirection p η b q x = (p.variances.2.1 / 2) *
      ∫ r in q..1, (cumulative η r - cumulative p.law r) *
        conditionalGradientEnergy p b q r x := by
    linear_combination hintg
  convert hU using 1
  exact hval.symm

end SpinGlass.W.GS013
