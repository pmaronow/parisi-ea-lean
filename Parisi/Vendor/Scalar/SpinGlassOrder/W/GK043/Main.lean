-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK043

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical NNReal

noncomputable section

open SpinGlass SpinGlass.BP SpinGlass.BP.GK

theorem le_of_mem_of_getLast? : ∀ (L : List ℝ) (z : ℝ), L.Pairwise (· < ·) →
    L.getLast? = some z → ∀ t ∈ L, t ≤ z
  | [], _, _, h, _, _ => by simp at h
  | [a], z, _, h, t, ht => by
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      simp only [List.mem_singleton] at ht
      subst ht; subst h; exact le_rfl
  | a :: b :: L, z, hp, h, t, ht => by
      rw [List.getLast?_cons_cons] at h
      have hp' := List.pairwise_cons.mp hp
      have hz : z ∈ b :: L := List.mem_of_getLast? h
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact (hp'.1 z hz).le
      · exact le_of_mem_of_getLast? (b :: L) z hp'.2 h t ht'

theorem head_split (L : List ℝ) (hhead : L.head? = some 0) (hpw : L.Pairwise (· < ·)) :
    ∃ rest : List ℝ, L = 0 :: rest ∧ ∀ t ∈ rest, 0 < t := by
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hhead
  refine ⟨rest, hrest, fun t ht => ?_⟩
  rw [hrest] at hpw
  exact (List.pairwise_cons.mp hpw).1 t ht

theorem prefix_eq_segment {V : Type} (p : GRID0.Trial V) (hp : IsTrialGrid p.law p.levels)
    (q : ℝ) (hq0 : 0 ≤ q) :
    p.levels.filter (fun r ↦ r < q) ++ [q] = p.segment 0 q := by
  obtain ⟨rest, hlev, hpos⟩ := head_split p.levels hp.1 hp.2.2.1
  unfold GRID0.Trial.segment
  rcases eq_or_lt_of_le hq0 with h0 | hlt
  · subst h0
    rw [hlev]
    simp only [↓reduceIte]
    have hnil : (0 :: rest).filter (fun r ↦ r < (0 : ℝ)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · simp
      · simp [not_lt.mpr (hpos a ha').le]
    simp [hnil]
  · have hne : (0 : ℝ) ≠ q := ne_of_lt hlt
    rw [hlev]
    simp only [hne, ↓reduceIte]
    have hfc : rest.filter (fun r ↦ decide (r < q)) =
        rest.filter (fun t ↦ decide (0 < t ∧ t < q)) := by
      apply List.filter_congr
      intro t ht
      have ht0 := hpos t ht
      by_cases htq : t < q
      · simp [htq, ht0]
      · simp [htq]
    simp [hlt, hfc]

theorem filter_tail_last : ∀ (L : List ℝ) (q : ℝ), L.Pairwise (· < ·) → (1 : ℝ) ∈ L →
    (∀ t ∈ L, t ≤ 1) → q < 1 →
    L.filter (fun r ↦ decide (q < r)) = L.filter (fun t ↦ decide (q < t ∧ t < 1)) ++ [1]
  | [], _, _, h, _, _ => by simp at h
  | a :: L, q, hp, h1, hle, hq => by
      obtain ⟨hal, hp'⟩ := List.pairwise_cons.mp hp
      rcases eq_or_lt_of_le (hle a (List.mem_cons_self)) with ha | ha
      · have hL : L = [] := by
          cases L with
          | nil => rfl
          | cons b L' =>
            have h1b := hal b (List.mem_cons_self)
            have hb := hle b (List.mem_cons_of_mem _ (List.mem_cons_self))
            linarith
        subst hL
        subst ha
        simp [hq]
      · have h1L : (1 : ℝ) ∈ L := by
          rcases List.mem_cons.mp h1 with h | h
          · linarith
          · exact h
        have ih := filter_tail_last L q hp' h1L
          (fun t ht ↦ hle t (List.mem_cons_of_mem _ ht)) hq
        by_cases hqa : q < a
        · simp [hqa, ha, ih]
        · simp [hqa, ih]

theorem tail_eq_segment {V : Type} (p : GRID0.Trial V) (hp : IsTrialGrid p.law p.levels)
    (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
    q :: p.tailAt q = p.segment q 1 := by
  have hle : ∀ t ∈ p.levels, t ≤ 1 := le_of_mem_of_getLast? p.levels 1 hp.2.2.1 hp.2.1
  have h1 : (1 : ℝ) ∈ p.levels := List.mem_of_getLast? hp.2.1
  unfold GRID0.Trial.segment GRID0.Trial.tailAt
  rcases eq_or_lt_of_le hq.2 with h1q | hlt
  · subst h1q
    simp only [↓reduceIte]
    have hnil : p.levels.filter (fun r ↦ decide (1 < r)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      simp [not_lt.mpr (hle a ha)]
    simp [hnil]
  · have hne : q ≠ 1 := ne_of_lt hlt
    simp only [hne, ↓reduceIte]
    rw [filter_tail_last p.levels q hp.2.2.1 h1 hle hlt]
    simp

theorem tail_one_eq_nil {V : Type} (p : GRID0.Trial V) (hp : IsTrialGrid p.law p.levels) :
    p.tailAt 1 = [] := by
  have hle : ∀ t ∈ p.levels, t ≤ 1 := le_of_mem_of_getLast? p.levels 1 hp.2.2.1 hp.2.1
  unfold GRID0.Trial.tailAt
  rw [List.filter_eq_nil_iff]
  intro a ha
  simp [not_lt.mpr (hle a ha)]

theorem history_eq_continuation {V : Type} [Fintype V] (bonds : Bond V → ℝ) (c : ℝ)
    (ν : OrderParameter) (f : Config V → ℝ) :
    ∀ (L : List ℝ) (x : V → ℝ),
      gridHistoryMean bonds c ν [] (fun y ↦ finiteGibbsMean (Sum.elim bonds y) f) L x =
        gridContinuationMean bonds c ν f L x
  | [], x => by simp [gridHistoryMean, gridContinuationMean]
  | [a], x => by simp [gridHistoryMean, gridContinuationMean]
  | a :: b :: L', x => by
      have ih := history_eq_continuation bonds c ν f (b :: L')
      have hfun : gridHistoryMean bonds c ν [] (fun y ↦ finiteGibbsMean (Sum.elim bonds y) f)
          (b :: L') = gridContinuationMean bonds c ν f (b :: L') := funext (fun y ↦ ih y)
      simp only [gridHistoryMean, gridContinuationMean, List.append_nil, hfun]

theorem gibbs_measurable {V : Type} [Fintype V] (bonds : Bond V → ℝ) (f : Config V → ℝ) :
    Measurable (fun y : V → ℝ ↦ finiteGibbsMean (Sum.elim bonds y) f) := by
  unfold finiteGibbsMean finitePartition finiteExponent fieldValue
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine Measurable.div ?_ ?_ <;> fun_prop

theorem gibbs_bounded {V : Type} [Fintype V] (bonds : Bond V → ℝ) (f : Config V → ℝ) :
    ∃ C : ℝ, ∀ y : V → ℝ, |finiteGibbsMean (Sum.elim bonds y) f| ≤ C := by
  refine ⟨∑ σ : Config V, |f σ|, fun y ↦ ?_⟩
  set ω : Disorder V := Sum.elim bonds y with hω
  have hZ : 0 < finitePartition ω := finitePartition_pos ω
  have hle : ∀ σ : Config V, Real.exp (finiteExponent ω σ) ≤ finitePartition ω := fun σ ↦
    Finset.single_le_sum (f := fun τ : Config V ↦ Real.exp (finiteExponent ω τ))
      (fun τ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ)
  unfold finiteGibbsMean
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |∑ σ : Config V, Real.exp (finiteExponent ω σ) * f σ|
      ≤ ∑ σ : Config V, |Real.exp (finiteExponent ω σ) * f σ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Config V, Real.exp (finiteExponent ω σ) * |f σ| := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ ∑ σ : Config V, finitePartition ω * |f σ| :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_right (hle σ) (abs_nonneg _)
    _ = finitePartition ω * ∑ σ : Config V, |f σ| := by rw [Finset.mul_sum]
    _ = (∑ σ : Config V, |f σ|) * finitePartition ω := mul_comm _ _

theorem main : SpinGlass.BP.GK.TrialExpectationsAsKernels := by
  intro V _ p hp hK q hq
  refine ⟨fun f hf hC ↦ ?_, fun b x f ↦ ?_⟩
  · unfold GRID0.Trial.expectAt
    congr 1
    funext ω
    rw [prefix_eq_segment p hp.2.2 q hq.1]
    have hgm : Measurable (fun x : V → ℝ ↦ f ((fun e ↦ ω (.inl e)), x)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    have hgb : ∃ C : ℝ, ∀ y, |f ((fun e ↦ ω (.inl e)), y)| ≤ C := by
      obtain ⟨C, hC⟩ := hC
      exact ⟨C, fun y ↦ hC _⟩
    have key := ((hK 0 ⟨le_rfl, zero_le_one⟩ q hq).2
      ((fun e ↦ ω (.inl e)), fieldValue ω)).2
      (fun x ↦ f ((fun e ↦ ω (.inl e)), x)) hgm hgb
    exact key.2
  · have hmeas := gibbs_measurable b f
    have hbdd := gibbs_bounded b f
    have key := ((hK q hq 1 ⟨hq.2, le_rfl⟩).2 (b, x)).2
      (fun y ↦ finiteGibbsMean (Sum.elim b y) f) hmeas hbdd
    refine Eq.trans ?_ key.2
    have hrec := history_eq_continuation b p.variances.2.1 p.law f (p.segment q 1) x
    have hseg := tail_eq_segment p hp.2.2 q hq
    have hnil := tail_one_eq_nil p hp.2.2
    unfold GRID0.Trial.continuation GRID0.Trial.transition
    rw [hseg, hnil]
    beta_reduce
    rw [hrec]

end

end SpinGlass.W.GK043
