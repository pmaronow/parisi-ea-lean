-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

namespace SpinGlass.W.GK028

open SpinGlass SpinGlass.BP.GK SpinGlass.BP.GRID0 MeasureTheory Set

noncomputable section

variable {V : Type} [Fintype V]

theorem finiteGridValue_cons_cons (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (q r : ℝ) (L : List ℝ) (x : V → ℝ) :
    finiteGridValue bonds c ν (q :: r :: L) x =
      (if 0 < cumulative ν q then
        (cumulative ν q)⁻¹ * Real.log (gridHeat (c * (r - q))
          (fun y ↦ Real.exp (cumulative ν q * finiteGridValue bonds c ν (r :: L) y)) x)
      else gridHeat (c * (r - q)) (finiteGridValue bonds c ν (r :: L)) x) := by
  rfl

theorem finiteGridValue_cons_congr (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (q h : ℝ) (M N : List ℝ)
    (hMN : finiteGridValue bonds c ν (h :: M) = finiteGridValue bonds c ν (h :: N)) :
    finiteGridValue bonds c ν (q :: h :: M) = finiteGridValue bonds c ν (q :: h :: N) := by
  funext x
  rw [finiteGridValue_cons_cons, finiteGridValue_cons_cons, hMN]

theorem finiteGridValue_prefix_congr (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (q : ℝ) (P : List ℝ) (h : ℝ) (M N : List ℝ)
    (hMN : finiteGridValue bonds c ν (h :: M) = finiteGridValue bonds c ν (h :: N)) :
    finiteGridValue bonds c ν (q :: (P ++ h :: M)) =
      finiteGridValue bonds c ν (q :: (P ++ h :: N)) := by
  induction P generalizing q with
  | nil => exact finiteGridValue_cons_congr bonds c ν q h M N hMN
  | cons r P ih =>
    simp only [List.cons_append]
    exact finiteGridValue_cons_congr bonds c ν q r (P ++ h :: M) (P ++ h :: N) (ih r)

theorem potential_insertion_step (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (old : List ℝ) (q : ℝ) (pre T : List ℝ) (l m u : ℝ)
    (hIns : ∀ (l m u : ℝ) (tail : List ℝ), l ≤ m → m ≤ u → cumulative ν m = cumulative ν l →
      finiteGridValue bonds c ν (l :: m :: u :: tail) = finiteGridValue bonds c ν (l :: u :: tail))
    (hcdf : ∀ l' m' : ℝ, l' ≤ m' → (∀ x ∈ old, x ∉ Ioc l' m') → cumulative ν m' = cumulative ν l')
    (hB : (pre ++ l :: m :: u :: T).Pairwise (· < ·))
    (hold : ∀ x ∈ old, x ∈ pre ++ l :: u :: T) :
    finiteGridValue bonds c ν (q :: (pre ++ l :: m :: u :: T).filter (fun r ↦ q < r)) =
      finiteGridValue bonds c ν (q :: (pre ++ l :: u :: T).filter (fun r ↦ q < r)) := by
  have h2 := (List.pairwise_append.1 hB).2.1
  have h3 := List.pairwise_cons.1 h2
  have h4 := List.pairwise_cons.1 h3.2
  have h5 := List.pairwise_cons.1 h4.2
  have hpre : ∀ x ∈ pre, x < l := fun x hx => (List.pairwise_append.1 hB).2.2 x hx l (by simp)
  have hT : ∀ x ∈ T, u < x := h5.1
  have hlm : l < m := h3.1 m (by simp)
  have hmu : m < u := h4.1 u (by simp)
  by_cases hm : m ≤ q
  ·
    have hl' : ¬ q < l := by linarith
    have hm' : ¬ q < m := by linarith
    have e : (pre ++ l :: m :: u :: T).filter (fun r ↦ q < r) =
        (pre ++ l :: u :: T).filter (fun r ↦ q < r) := by
      simp [List.filter_append, List.filter_cons, hl', hm']
    rw [e]
  · simp only [not_le] at hm
    by_cases hl : l ≤ q
    ·
      have hpre_nil : (pre.filter (fun r ↦ q < r)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hqx
        have := hpre x hx
        simp only [decide_eq_true_eq] at hqx
        linarith
      have hcum : cumulative ν m = cumulative ν q := by
        refine hcdf q m (le_of_lt hm) ?_
        intro x hx hI
        rcases List.mem_append.1 (hold x hx) with h | h
        · have := hpre x h
          linarith [hI.1]
        · rcases List.mem_cons.1 h with rfl | h
          · linarith [hI.1]
          · rcases List.mem_cons.1 h with rfl | h
            · linarith [hI.2]
            · linarith [hT x h, hI.2]
      have eB : (pre ++ l :: m :: u :: T).filter (fun r ↦ q < r) =
          m :: u :: T.filter (fun r ↦ q < r) := by
        have hl' : ¬ q < l := by linarith
        have hmq : q < m := hm
        have huq : q < u := by linarith
        simp [List.filter_append, hl', hmq, huq, hpre_nil]
      have eS : (pre ++ l :: u :: T).filter (fun r ↦ q < r) =
          u :: T.filter (fun r ↦ q < r) := by
        have hl' : ¬ q < l := by linarith
        have huq : q < u := by linarith
        simp [List.filter_append, hl', huq, hpre_nil]
      rw [eB, eS]
      exact hIns q m u (T.filter (fun r ↦ q < r)) (le_of_lt hm) (le_of_lt hmu) hcum
    ·
      simp only [not_le] at hl
      have hcum : cumulative ν m = cumulative ν l := by
        refine hcdf l m (le_of_lt hlm) ?_
        intro x hx hI
        rcases List.mem_append.1 (hold x hx) with h | h
        · have := hpre x h
          linarith [hI.1]
        · rcases List.mem_cons.1 h with rfl | h
          · linarith [hI.1]
          · rcases List.mem_cons.1 h with rfl | h
            · linarith [hI.2]
            · linarith [hT x h, hI.2]
      have eB : (pre ++ l :: m :: u :: T).filter (fun r ↦ q < r) =
          pre.filter (fun r ↦ q < r) ++ l :: m :: u :: T.filter (fun r ↦ q < r) := by
        have hql : q < l := hl
        have hqm : q < m := by linarith
        have hqu : q < u := by linarith
        simp [List.filter_append, hql, hqm, hqu]
      have eS : (pre ++ l :: u :: T).filter (fun r ↦ q < r) =
          pre.filter (fun r ↦ q < r) ++ l :: u :: T.filter (fun r ↦ q < r) := by
        have hql : q < l := hl
        have hqu : q < u := by linarith
        simp [List.filter_append, hql, hqu]
      rw [eB, eS]
      have hlm_val : finiteGridValue bonds c ν (l :: m :: u :: T.filter (fun r ↦ q < r)) =
          finiteGridValue bonds c ν (l :: u :: T.filter (fun r ↦ q < r)) :=
        hIns l m u _ (le_of_lt hlm) (le_of_lt hmu) hcum
      exact finiteGridValue_prefix_congr bonds c ν q (pre.filter (fun r ↦ q < r)) l
        (m :: u :: T.filter (fun r ↦ q < r)) (u :: T.filter (fun r ↦ q < r)) hlm_val

theorem main : PotentialRefinement := by
  intro hOrd hCDF V _ p hp hIns levels hgrid hsub q _hq b x
  have hold : IsTrialGrid p.law p.levels := hp.2.2
  have hfin : finiteGridValue b p.variances.2.1 p.law (q :: levels.filter (fun r ↦ q < r)) =
      finiteGridValue b p.variances.2.1 p.law (q :: p.levels.filter (fun r ↦ q < r)) := by
    refine hOrd p.levels levels hold.2.2.1 hgrid.2.2.1
      (by rw [hold.1, hgrid.1]) (by rw [hold.2.1, hgrid.2.1]) hsub
      (fun L ↦ finiteGridValue b p.variances.2.1 p.law (q :: L.filter (fun r ↦ q < r)) =
        finiteGridValue b p.variances.2.1 p.law (q :: p.levels.filter (fun r ↦ q < r)))
      rfl ?_
    intro pre T l m u hB hold' hP
    have hstep := potential_insertion_step b p.variances.2.1 p.law p.levels q pre T l m u
      (fun l m u tail h1 h2 h3 ↦ (hIns b l m u tail h1 h2 h3).1)
      (fun l' m' h1 h2 ↦ hCDF p.law p.levels hold l' m' h1 h2) hB hold'
    exact hstep.trans hP
  exact congrFun hfin x

end

end SpinGlass.W.GK028
