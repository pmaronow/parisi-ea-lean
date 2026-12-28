-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC016

open MeasureTheory Set SpinGlass.BP.GRID0 SpinGlass.BP.GC
open scoped BigOperators Classical

noncomputable def prodEntry {V : Type} [Fintype V] (p : Trial V) (b : Bond V → ℝ) (i j k : V) (s : ℝ)
    (y : V → ℝ) : ℝ :=
  spatialPartial [k, i] (p.potential b s) y * spatialPartial [j, k] (p.potential b s) y

theorem transition_sum_eq {V : Type} [Fintype V] (p : Trial V) (q r : ℝ)
    (b : Bond V → ℝ) (x : V → ℝ)
    (hK1 : ∀ f : (V → ℝ) → ℝ, Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      Integrable f (p.transitionLaw b q r x) ∧
        p.transition b q r x f = ∫ y, f y ∂(p.transitionLaw b q r x))
    (φ : V → (V → ℝ) → ℝ) (hm : ∀ k, Measurable (φ k))
    (hb : ∀ k, ∃ C : ℝ, ∀ y, |φ k y| ≤ C) :
    p.transition b q r x (fun y ↦ ∑ k, φ k y) = ∑ k, p.transition b q r x (φ k) := by
  choose Ck hCk using hb
  have hbs : ∀ y, |∑ k, φ k y| ≤ ∑ k, |Ck k| := fun y ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ (hCk k y).trans (le_abs_self _))
  have hsum_m : Measurable (fun y ↦ ∑ k, φ k y) :=
    Finset.measurable_sum Finset.univ (fun k _ ↦ hm k)
  rw [(hK1 _ hsum_m ⟨∑ k, |Ck k|, hbs⟩).2]
  rw [integral_finsetSum Finset.univ (fun k _ ↦ (hK1 _ (hm k) ⟨Ck k, hCk k⟩).1)]
  exact Finset.sum_congr rfl (fun k _ ↦ (hK1 _ (hm k) ⟨Ck k, hCk k⟩).2.symm)

theorem main : SpinGlass.BP.GC.ConditionalHessianSquare := by
  intro hK hI hC hP V _ p hp hT
  have hKp := hK.2.2 V p hp
  obtain ⟨hK1, -, -, -, -, -, -, -, -, -, hDeriv, -⟩ := hKp
  obtain ⟨hMono, hBound, -⟩ := hC V p hp

  have hcell_cont : ∀ q ∈ Icc (0 : ℝ) 1, ∀ (b : Bond V → ℝ) (x : V → ℝ) (i j : V),
      ContinuousOn (fun s ↦ conditionalHessianSquare p b q x i j s) (Icc q 1) := by
    intro q hq b x i j
    have key := hI V p
      (fun l u ↦ q ≤ l → ContinuousOn (fun s ↦ conditionalHessianSquare p b q x i j s) (Icc l u))
      (fun q' _ ↦ fun _ ↦ by
        rw [Icc_self]
        exact continuousOn_singleton _ _)
      (by
        intro l u hcell hql
        have hl0 : 0 ≤ l := hcell.1
        have hlu : l < u := hcell.2.1
        have hu1 : u ≤ 1 := hcell.2.2.1
        have hq0 : 0 ≤ q := hq.1
        have hmax : max q l = l := max_eq_right hql

        have hprod : ∀ k : V, ∃ dt : ℝ → (V → ℝ) → ℝ,
            IsTransitionTest l u (prodEntry p b i j k) dt := by
          intro k
          have h1 : IsTransitionTest l u (fun r ↦ spatialPartial [k, i] (p.potential b r))
              (timePartial l u (fun r ↦ spatialPartial [k, i] (p.potential b r))) :=
            hT l u hcell b [k, i] (List.cons_ne_nil _ _)
          have h2 : IsTransitionTest l u (fun r ↦ spatialPartial [j, k] (p.potential b r))
              (timePartial l u (fun r ↦ spatialPartial [j, k] (p.potential b r))) :=
            hT l u hcell b [j, k] (List.cons_ne_nil _ _)
          exact ⟨_, (hP V p b l u 0 _ _ _ _ h1 h2).1⟩
        choose dt hdt using hprod

        have hcontk : ∀ k : V, ContinuousOn
            (fun v ↦ p.transition b q v x (prodEntry p b i j k v)) (Icc l u) := by
          intro k r hr
          have hr' : r ∈ Icc (max q l) u := by rw [hmax]; exact hr
          have hd := hDeriv l u hcell q ⟨hq0, lt_of_le_of_lt hql hlu⟩ r hr'
            (prodEntry p b i j k) (dt k) (hdt k) b x
          rw [hmax] at hd
          exact hd.continuousWithinAt

        have hmeasb : ∀ s ∈ Icc l u, (∀ k : V, Measurable (prodEntry p b i j k s)) ∧
            (∀ k : V, ∃ C : ℝ, ∀ y, |prodEntry p b i j k s y| ≤ C) := by
          intro s hs
          constructor
          · intro k
            have hc1 : ContinuousOn (fun z : ℝ × (V → ℝ) ↦ prodEntry p b i j k z.1 z.2)
                (Icc l u ×ˢ univ) := (hdt k).2.1.fst
            have hcs : Continuous (fun y ↦ prodEntry p b i j k s y) :=
              hc1.comp_continuous (f := fun y : V → ℝ ↦ (s, y))
                (continuous_const.prodMk continuous_id) (fun y ↦ ⟨hs, Set.mem_univ _⟩)
            exact hcs.measurable
          · intro k
            obtain ⟨C, hC'⟩ := (hdt k).2.2
            exact ⟨C, fun y ↦ (hC' s hs y).1⟩

        have hsum : ∀ s ∈ Icc l u, conditionalHessianSquare p b q x i j s =
            ∑ k, p.transition b q s x (prodEntry p b i j k s) := by
          intro s hs
          have hs' : s ∈ Icc q 1 := ⟨hql.trans hs.1, hs.2.trans hu1⟩
          obtain ⟨hm, hb⟩ := hmeasb s hs
          have hfun : (fun y ↦ (p.hessian b s y * p.hessian b s y) i j) =
              fun y ↦ ∑ k, prodEntry p b i j k s y := by
            funext y
            rw [Matrix.mul_apply]
            rfl
          show p.transition b q s x (fun y ↦ (p.hessian b s y * p.hessian b s y) i j) = _
          rw [hfun]
          exact transition_sum_eq p q s b x
            (fun f hf hbd ↦ ((hK1 q hq s hs').2 b x).2 f hf hbd)
            (fun k ↦ prodEntry p b i j k s) hm hb
        have hcontSum : ContinuousOn
            (fun s ↦ ∑ k, p.transition b q s x (prodEntry p b i j k s)) (Icc l u) :=
          continuousOn_finsetSum Finset.univ (fun k _ ↦ hcontk k)
        exact hcontSum.congr (fun s hs ↦ hsum s hs))
      (by
        intro l s u _ hs hu h1 h2 hql
        have hls : l ≤ s := hs.1
        have hsu : s ≤ u := hu.1
        have e1 := h1 hql
        have e2 := h2 (hql.trans hls)
        rw [← Icc_union_Icc_eq_Icc hls hsu]
        exact ContinuousOn.union_of_isClosed e1 e2 isClosed_Icc isClosed_Icc)
      q hq 1 ⟨hq.2, le_rfl⟩
    exact key le_rfl

  intro q hq b x i j
  dsimp only
  have hA : ContinuousOn (fun s ↦ conditionalHessianSquare p b q x i j s) (Icc q 1) :=
    hcell_cont q hq b x i j
  refine ⟨hA, fun r hr ↦ ⟨?_, ?_⟩⟩
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.1]
    exact hA.mono (Icc_subset_Icc_right hr.2)
  · have hAint : IntervalIntegrable (fun s ↦ conditionalHessianSquare p b q x i j s)
        volume q r := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.1]
      exact hA.mono (Icc_subset_Icc_right hr.2)
    rw [intervalIntegrable_iff] at hAint ⊢
    exact Integrable.bdd_mul (c := 1) hAint (hMono.measurable.aestronglyMeasurable)
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(hBound s).1, (hBound s).2])

end SpinGlass.W.GC016
