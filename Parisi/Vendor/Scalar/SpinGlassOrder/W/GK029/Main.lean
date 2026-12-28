-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK029

open MeasureTheory ProbabilityTheory Set
open SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.GK

noncomputable section

variable {V : Type} [Fintype V]

def tiltStep (a d : ℝ) (F : (V → ℝ) → ℝ) : (V → ℝ) → ℝ := fun x ↦
  if 0 < a then a⁻¹ * Real.log (gridHeat d (fun y ↦ Real.exp (a * F y)) x)
  else gridHeat d F x

def CutSplit (c : ℝ) (ν : OrderParameter) : Prop :=
  ∀ (b : Bond V → ℝ) (front : List ℝ) (r : ℝ) (rest tail : List ℝ) (x : V → ℝ),
    (transitionLawAlong b c ν (rest ++ tail) (front ++ [r]) x).bind
        (transitionLawAlong b c ν tail (r :: rest)) =
      transitionLawAlong b c ν tail (front ++ r :: rest) x

theorem fGV_cons_cons (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) (q h : ℝ) (Z : List ℝ) :
    finiteGridValue bonds c ν (q :: h :: Z) =
      tiltStep (cumulative ν q) (c * (h - q)) (finiteGridValue bonds c ν (h :: Z)) := by
  funext x
  rfl

theorem fGV_cons_congr (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) (q h : ℝ) {Z Z' : List ℝ}
    (hf : finiteGridValue bonds c ν (h :: Z) = finiteGridValue bonds c ν (h :: Z')) :
    finiteGridValue bonds c ν (q :: h :: Z) = finiteGridValue bonds c ν (q :: h :: Z') := by
  rw [fGV_cons_cons, fGV_cons_cons, hf]

theorem tiltedStepLaw_congr (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) (q r : ℝ)
    {t t' : List ℝ} (hf : finiteGridValue bonds c ν (r :: t) = finiteGridValue bonds c ν (r :: t')) :
    tiltedStepLaw bonds c ν q r t = tiltedStepLaw bonds c ν q r t' := by
  funext x
  have hc := fGV_cons_congr bonds c ν q r hf
  simp only [tiltedStepLaw, hf, hc]

theorem tl_cons (bonds : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) (T : List ℝ) (q r : ℝ)
    (rest : List ℝ) (x : V → ℝ) :
    transitionLawAlong bonds c ν T (q :: r :: rest) x =
      (tiltedStepLaw bonds c ν q r (rest ++ T) x).bind
        (transitionLawAlong bonds c ν T (r :: rest)) := rfl

theorem fGV_insert (c : ℝ) (ν : OrderParameter) (hI : EqualTiltGridStepInsertion V c ν)
    (bonds : Bond V → ℝ) (l m u : ℝ) (hlm : l ≤ m) (hmu : m ≤ u)
    (hcum : cumulative ν m = cumulative ν l) (P R : List ℝ) :
    finiteGridValue bonds c ν (P ++ l :: m :: u :: R) =
      finiteGridValue bonds c ν (P ++ l :: u :: R) := by
  induction P with
  | nil => exact (hI bonds l m u R hlm hmu hcum).1
  | cons q P ih =>
    cases P with
    | nil => exact fGV_cons_congr bonds c ν q l (hI bonds l m u R hlm hmu hcum).1
    | cons h P =>
      simp only [List.cons_append] at ih ⊢
      exact fGV_cons_congr bonds c ν q h ih

theorem tl_base (c : ℝ) (ν : OrderParameter) (hsplit : CutSplit (V := V) c ν)
    (hI : EqualTiltGridStepInsertion V c ν) (bonds : Bond V → ℝ) (l m u : ℝ) (R T : List ℝ)
    (hlm : l ≤ m) (hmu : m ≤ u) (hcum : cumulative ν m = cumulative ν l) (x : V → ℝ) :
    transitionLawAlong bonds c ν T (l :: m :: u :: R) x =
      transitionLawAlong bonds c ν T (l :: u :: R) x := by
  have key : transitionLawAlong bonds c ν (R ++ T) [l, m, u] x =
      transitionLawAlong bonds c ν (R ++ T) [l, u] x := by
    calc transitionLawAlong bonds c ν (R ++ T) [l, m, u] x
        = (tiltedStepLaw bonds c ν l m (u :: (R ++ T)) x).bind
            (fun y ↦ (tiltedStepLaw bonds c ν m u (R ++ T) y).bind Measure.dirac) := rfl
      _ = (tiltedStepLaw bonds c ν l m (u :: (R ++ T)) x).bind
            (tiltedStepLaw bonds c ν m u (R ++ T)) := by simp only [Measure.bind_dirac]
      _ = tiltedStepLaw bonds c ν l u (R ++ T) x := (hI bonds l m u (R ++ T) hlm hmu hcum).2 x
      _ = (tiltedStepLaw bonds c ν l u (R ++ T) x).bind Measure.dirac := Measure.bind_dirac.symm
      _ = transitionLawAlong bonds c ν (R ++ T) [l, u] x := rfl
  have hm : transitionLawAlong bonds c ν T (l :: m :: u :: R) x =
      (transitionLawAlong bonds c ν (R ++ T) [l, m, u] x).bind
        (transitionLawAlong bonds c ν T (u :: R)) := (hsplit bonds [l, m] u R T x).symm
  have hl : (transitionLawAlong bonds c ν (R ++ T) [l, u] x).bind
        (transitionLawAlong bonds c ν T (u :: R)) = transitionLawAlong bonds c ν T (l :: u :: R) x :=
    hsplit bonds [l] u R T x
  rw [hm, key, hl]

theorem tl_insert (c : ℝ) (ν : OrderParameter) (hsplit : CutSplit (V := V) c ν)
    (hI : EqualTiltGridStepInsertion V c ν) (bonds : Bond V → ℝ) (P : List ℝ) :
    ∀ (l m u : ℝ) (R T : List ℝ), l ≤ m → m ≤ u → cumulative ν m = cumulative ν l →
      ∀ x : V → ℝ, transitionLawAlong bonds c ν T (P ++ l :: m :: u :: R) x =
        transitionLawAlong bonds c ν T (P ++ l :: u :: R) x := by
  induction P with
  | nil =>
    intro l m u R T hlm hmu hcum x
    exact tl_base c ν hsplit hI bonds l m u R T hlm hmu hcum x
  | cons q P ih =>
    intro l m u R T hlm hmu hcum x
    cases P with
    | nil =>
      have h1 : transitionLawAlong bonds c ν T (l :: m :: u :: R) =
          transitionLawAlong bonds c ν T (l :: u :: R) :=
        funext fun y ↦ tl_base c ν hsplit hI bonds l m u R T hlm hmu hcum y
      have h2 : tiltedStepLaw bonds c ν q l ((m :: u :: R) ++ T) =
          tiltedStepLaw bonds c ν q l ((u :: R) ++ T) :=
        tiltedStepLaw_congr bonds c ν q l (by
          simpa [List.append_assoc] using
            fGV_insert c ν hI bonds l m u hlm hmu hcum [] (R ++ T))
      show transitionLawAlong bonds c ν T (q :: l :: m :: u :: R) x =
        transitionLawAlong bonds c ν T (q :: l :: u :: R) x
      rw [tl_cons bonds c ν T q l (m :: u :: R) x, tl_cons bonds c ν T q l (u :: R) x, h1, h2]
    | cons h P =>
      have h1 : transitionLawAlong bonds c ν T (h :: (P ++ l :: m :: u :: R)) =
          transitionLawAlong bonds c ν T (h :: (P ++ l :: u :: R)) :=
        funext fun y ↦ ih l m u R T hlm hmu hcum y
      have h2 : tiltedStepLaw bonds c ν q h ((P ++ l :: m :: u :: R) ++ T) =
          tiltedStepLaw bonds c ν q h ((P ++ l :: u :: R) ++ T) :=
        tiltedStepLaw_congr bonds c ν q h (by
          simpa [List.append_assoc] using
            fGV_insert c ν hI bonds l m u hlm hmu hcum (h :: P) (R ++ T))
      show transitionLawAlong bonds c ν T (q :: h :: (P ++ l :: m :: u :: R)) x =
        transitionLawAlong bonds c ν T (q :: h :: (P ++ l :: u :: R)) x
      rw [tl_cons bonds c ν T q h (P ++ l :: m :: u :: R) x,
        tl_cons bonds c ν T q h (P ++ l :: u :: R) x, h1, h2]

theorem tl_tail_change (c : ℝ) (ν : OrderParameter) (bonds : Bond V → ℝ) (r : ℝ)
    (T1 T2 : List ℝ)
    (hW : ∀ W : List ℝ, W.getLast? = some r →
      finiteGridValue bonds c ν (W ++ T2) = finiteGridValue bonds c ν (W ++ T1)) :
    ∀ S : List ℝ, S.getLast? = some r → ∀ x : V → ℝ,
      transitionLawAlong bonds c ν T2 S x = transitionLawAlong bonds c ν T1 S x := by
  intro S
  induction S with
  | nil => intro h; simp at h
  | cons a S ih =>
    intro hS
    cases S with
    | nil => intro x; rfl
    | cons b Z =>
      intro x
      have hS' : (b :: Z).getLast? = some r := by simpa using hS
      have hf : finiteGridValue bonds c ν (b :: (Z ++ T2)) =
          finiteGridValue bonds c ν (b :: (Z ++ T1)) := by
        simpa using hW (b :: Z) hS'
      have hh : transitionLawAlong bonds c ν T2 (b :: Z) =
          transitionLawAlong bonds c ν T1 (b :: Z) := funext (ih hS')
      rw [tl_cons bonds c ν T2 a b Z x, tl_cons bonds c ν T1 a b Z x,
        tiltedStepLaw_congr bonds c ν a b hf, hh]

theorem filter_insert_false (P : ℝ → Bool) (A B : List ℝ) (l m u : ℝ) (hm : P m = false) :
    (A ++ l :: m :: u :: B).filter P = (A ++ l :: u :: B).filter P := by
  simp [List.filter_append, List.filter_cons, hm]

theorem cum_const (hCDF : GridCDFConstant) (p : SpinGlass.BP.GRID0.Trial V) (hp : p.Valid)
    (A B : List ℝ) (l m u : ℝ) (hA : ∀ a ∈ A, a < l) (hB : ∀ t ∈ B, u < t) (hmu : m < u)
    (hold : ∀ t ∈ p.levels, t ∈ A ++ l :: u :: B) (lam : ℝ) (h1 : l ≤ lam) (h2 : lam < m) :
    cumulative p.law m = cumulative p.law lam := by
  refine hCDF p.law p.levels hp.2.2 lam m h2.le ?_
  intro t ht hmem
  obtain ⟨h3, h4⟩ := hmem
  have hm := hold t ht
  simp only [List.mem_append, List.mem_cons] at hm
  rcases hm with h | h | h | h
  · linarith [hA t h]
  · linarith
  · linarith
  · linarith [hB t h]

theorem single_insert (hCDF : GridCDFConstant) (p : SpinGlass.BP.GRID0.Trial V) (hp : p.Valid)
    (hI : EqualTiltGridStepInsertion V p.variances.2.1 p.law)
    (hsplit : CutSplit (V := V) p.variances.2.1 p.law)
    (A B : List ℝ) (l m u : ℝ) (hA : ∀ a ∈ A, a < l) (hB : ∀ t ∈ B, u < t)
    (hlm : l < m) (hmu : m < u) (hold : ∀ t ∈ p.levels, t ∈ A ++ l :: u :: B)
    (bonds : Bond V → ℝ) (q r : ℝ) (hqr : q ≤ r) (x : V → ℝ) :
    ({ p with levels := A ++ l :: m :: u :: B } : SpinGlass.BP.GRID0.Trial V).transitionLaw bonds q r x =
      ({ p with levels := A ++ l :: u :: B } : SpinGlass.BP.GRID0.Trial V).transitionLaw bonds q r x := by
  have cum := fun (lam : ℝ) (h1 : l ≤ lam) (h2 : lam < m) =>
    cum_const hCDF p hp A B l m u hA hB hmu hold lam h1 h2
  have hseg : ∀ G : List ℝ, q ≠ r →
      ({ p with levels := G } : SpinGlass.BP.GRID0.Trial V).transitionLaw bonds q r x =
        transitionLawAlong bonds p.variances.2.1 p.law (G.filter (fun t ↦ r < t))
          ((q :: G.filter (fun t ↦ q < t ∧ t < r)) ++ [r]) x := by
    intro G hne
    simp only [SpinGlass.BP.GRID0.Trial.transitionLaw, SpinGlass.BP.GRID0.Trial.segment,
      SpinGlass.BP.GRID0.Trial.tailAt, hne, ↓reduceIte]
  by_cases hqr' : q = r
  · subst hqr'
    simp only [SpinGlass.BP.GRID0.Trial.transitionLaw, SpinGlass.BP.GRID0.Trial.segment,
     ↓reduceIte]
    rfl
  have hlt : q < r := lt_of_le_of_ne hqr hqr'
  rw [hseg _ hqr', hseg _ hqr']
  by_cases hsm : q < m ∧ m < r
  ·
    have hT : (A ++ l :: m :: u :: B).filter (fun t ↦ r < t) =
        (A ++ l :: u :: B).filter (fun t ↦ r < t) :=
      filter_insert_false (fun t ↦ decide (r < t)) A B l m u (decide_eq_false (not_lt.mpr hsm.2.le))
    rw [hT]
    have hlr : l < r := by linarith [hsm.2]
    have huq : q < u := by linarith [hsm.1]
    rcases lt_or_ge q l with hql | hql
    · rcases lt_or_ge u r with hur | hur
      · have e2 : (q :: (A ++ l :: m :: u :: B).filter (fun t ↦ q < t ∧ t < r)) ++ [r] =
            (q :: A.filter (fun t ↦ q < t ∧ t < r)) ++ l :: m :: u ::
              (B.filter (fun t ↦ q < t ∧ t < r) ++ [r]) := by
          simp [List.filter_append,hql, hlr, hsm.1, hsm.2, huq, hur]
        have e1 : (q :: (A ++ l :: u :: B).filter (fun t ↦ q < t ∧ t < r)) ++ [r] =
            (q :: A.filter (fun t ↦ q < t ∧ t < r)) ++ l :: u ::
              (B.filter (fun t ↦ q < t ∧ t < r) ++ [r]) := by
          simp [List.filter_append,hql, hlr, huq, hur]
        rw [e2, e1]
        exact tl_insert p.variances.2.1 p.law hsplit hI bonds _ l m u _ _ hlm.le hmu.le
          (cum l le_rfl hlm) x
      · have hBn : B.filter (fun t ↦ q < t ∧ t < r) = [] :=
          List.filter_eq_nil_iff.2 (fun t ht ↦ by
            simp only [decide_eq_true_eq]
            intro h
            linarith [hB t ht, h.2])
        have hPl0 : decide (q < l ∧ l < r) = true := decide_eq_true ⟨hql, hlr⟩
        have hPm0 : decide (q < m ∧ m < r) = true := decide_eq_true hsm
        have hPu' : decide (q < u ∧ u < r) = false :=
          decide_eq_false (fun h ↦ absurd h.2 (not_lt.mpr hur))
        have e2 : (q :: (A ++ l :: m :: u :: B).filter (fun t ↦ q < t ∧ t < r)) ++ [r] =
            (q :: A.filter (fun t ↦ q < t ∧ t < r)) ++ l :: m :: r :: [] := by
          simp only [List.filter_append, List.filter_cons, hPl0, hPm0, hPu',
            Bool.false_eq_true, ↓reduceIte]
          rw [hBn]
          simp only [List.nil_append,List.cons_append, List.append_assoc]
        have e1 : (q :: (A ++ l :: u :: B).filter (fun t ↦ q < t ∧ t < r)) ++ [r] =
            (q :: A.filter (fun t ↦ q < t ∧ t < r)) ++ l :: r :: [] := by
          simp only [List.filter_append, List.filter_cons, hPl0, hPu',
            Bool.false_eq_true, ↓reduceIte]
          rw [hBn]
          simp only [List.nil_append,List.cons_append, List.append_assoc]
        rw [e2, e1]
        exact tl_insert p.variances.2.1 p.law hsplit hI bonds _ l m r [] _ hlm.le hsm.2.le
          (cum l le_rfl hlm) x
    · have hAn : A.filter (fun t ↦ q < t ∧ t < r) = [] :=
        List.filter_eq_nil_iff.2 (fun t ht ↦ by
          simp only [decide_eq_true_eq]
          intro h
          linarith [hA t ht, h.1])
      rcases lt_or_ge u r with hur | hur
      · have e2 : (q :: (A ++ l :: m :: u :: B).filter (fun t ↦ q < t ∧ t < r)) ++ [r] =
            q :: m :: u :: (B.filter (fun t ↦ q < t ∧ t < r) ++ [r]) := by
          have hPl1 : decide (q < l ∧ l < r) = false :=
            decide_eq_false (fun h ↦ absurd h.1 (not_lt.mpr hql))
          have hPm0 : decide (q < m ∧ m < r) = true := decide_eq_true hsm
          have hPu0 : decide (q < u ∧ u < r) = true := decide_eq_true ⟨huq, hur⟩
          simp only [List.filter_append, List.filter_cons, hPl1, hPm0, hPu0,
            Bool.false_eq_true, ↓reduceIte]
          rw [hAn]
          simp only [List.nil_append,List.cons_append]
        have e1 : (q :: (A ++ l :: u :: B).filter (fun t ↦ q < t ∧ t < r)) ++ [r] =
            q :: u :: (B.filter (fun t ↦ q < t ∧ t < r) ++ [r]) := by
          have hPl1 : decide (q < l ∧ l < r) = false :=
            decide_eq_false (fun h ↦ absurd h.1 (not_lt.mpr hql))
          have hPu0 : decide (q < u ∧ u < r) = true := decide_eq_true ⟨huq, hur⟩
          simp only [List.filter_append, List.filter_cons, hPl1, hPu0,
            Bool.false_eq_true, ↓reduceIte]
          rw [hAn]
          simp only [List.nil_append,List.cons_append]
        rw [e2, e1]
        exact tl_insert p.variances.2.1 p.law hsplit hI bonds [] q m u _ _ hsm.1.le hmu.le
          (cum q hql hsm.1) x
      · have hBn : B.filter (fun t ↦ q < t ∧ t < r) = [] :=
          List.filter_eq_nil_iff.2 (fun t ht ↦ by
            simp only [decide_eq_true_eq]
            intro h
            linarith [hB t ht, h.2])
        have hPl1 : decide (q < l ∧ l < r) = false :=
          decide_eq_false (fun h ↦ absurd h.1 (not_lt.mpr hql))
        have hPm0 : decide (q < m ∧ m < r) = true := decide_eq_true hsm
        have hPu' : decide (q < u ∧ u < r) = false :=
          decide_eq_false (fun h ↦ absurd h.2 (not_lt.mpr hur))
        have e2 : (q :: (A ++ l :: m :: u :: B).filter (fun t ↦ q < t ∧ t < r)) ++ [r] =
            q :: m :: r :: [] := by
          simp only [List.filter_append, List.filter_cons, hPl1, hPm0, hPu',
            Bool.false_eq_true, ↓reduceIte]
          rw [hAn, hBn]
          simp only [List.nil_append,List.cons_append]
        have e1 : (q :: (A ++ l :: u :: B).filter (fun t ↦ q < t ∧ t < r)) ++ [r] =
            q :: r :: [] := by
          simp only [List.filter_append, List.filter_cons, hPl1, hPu',
            Bool.false_eq_true, ↓reduceIte]
          rw [hAn, hBn]
          simp only [List.nil_append, List.append_nil, List.cons_append]
        rw [e2, e1]
        exact tl_insert p.variances.2.1 p.law hsplit hI bonds [] q m r [] _ hsm.1.le hsm.2.le
          (cum q hql hsm.1) x
  · by_cases hrm : r < m
    ·
      have hSeg : (q :: (A ++ l :: m :: u :: B).filter (fun t ↦ q < t ∧ t < r)) ++ [r] =
          (q :: (A ++ l :: u :: B).filter (fun t ↦ q < t ∧ t < r)) ++ [r] := by
        rw [filter_insert_false (fun t ↦ decide (q < t ∧ t < r)) A B l m u
          (decide_eq_false hsm)]
      rw [hSeg]
      have hS : ((q :: (A ++ l :: u :: B).filter (fun t ↦ q < t ∧ t < r)) ++ [r]).getLast? =
          some r := List.getLast?_concat
      refine tl_tail_change p.variances.2.1 p.law bonds r
        ((A ++ l :: u :: B).filter (fun t ↦ r < t)) ((A ++ l :: m :: u :: B).filter (fun t ↦ r < t))
        ?_ _ hS x
      intro W hW
      by_cases hrl : r < l
      · have hru : r < u := by linarith
        have hBp : B.filter (fun t ↦ r < t) = B :=
          List.filter_eq_self.2 (fun t ht ↦ decide_eq_true (by linarith [hB t ht]))
        have hF2 : (A ++ l :: m :: u :: B).filter (fun t ↦ r < t) =
            A.filter (fun t ↦ r < t) ++ l :: m :: u :: B := by
          simp [List.filter_append,hBp, hrl, hrm, hru]
        have hF1 : (A ++ l :: u :: B).filter (fun t ↦ r < t) =
            A.filter (fun t ↦ r < t) ++ l :: u :: B := by
          simp [List.filter_append,hBp, hrl, hru]
        rw [hF2, hF1]
        have := fGV_insert p.variances.2.1 p.law hI bonds l m u hlm.le hmu.le
          (cum l le_rfl hlm) (W ++ A.filter (fun t ↦ r < t)) B
        simpa [List.append_assoc] using this
      · have hrl' : l ≤ r := not_lt.mp hrl
        have hru : r < u := by linarith
        have hFA : A.filter (fun t ↦ r < t) = [] :=
          List.filter_eq_nil_iff.2 (fun t ht ↦ by
            simp only [decide_eq_true_eq]
            intro h
            linarith [hA t ht, h])
        have hBp : B.filter (fun t ↦ r < t) = B :=
          List.filter_eq_self.2 (fun t ht ↦ decide_eq_true (by linarith [hB t ht]))
        have hF2 : (A ++ l :: m :: u :: B).filter (fun t ↦ r < t) = m :: u :: B := by
          simp [List.filter_append,hFA, hBp, hrl, hrm,hru]
        have hF1 : (A ++ l :: u :: B).filter (fun t ↦ r < t) = u :: B := by
          simp [List.filter_append,hFA, hBp, hrl,hru]
        rw [hF2, hF1]
        rcases List.eq_nil_or_concat W with h | ⟨W', b, rfl⟩
        · subst h
          simp at hW
        · have hb : b = r := by simpa using hW
          subst hb
          have := fGV_insert p.variances.2.1 p.law hI bonds b m u hrm.le hmu.le
            (cum b hrl' hrm) W' B
          simpa [List.concat_eq_append, List.append_assoc] using this
    ·
      have hT : (A ++ l :: m :: u :: B).filter (fun t ↦ r < t) =
          (A ++ l :: u :: B).filter (fun t ↦ r < t) :=
        filter_insert_false (fun t ↦ decide (r < t)) A B l m u (decide_eq_false hrm)
      have hS : (A ++ l :: m :: u :: B).filter (fun t ↦ q < t ∧ t < r) =
          (A ++ l :: u :: B).filter (fun t ↦ q < t ∧ t < r) :=
        filter_insert_false (fun t ↦ decide (q < t ∧ t < r)) A B l m u (decide_eq_false hsm)
      rw [hT, hS]

theorem main : SpinGlass.BP.GK.TransitionRefinement := by
  intro hOrd hCDF hAS V _ p hp hI hmeas levels hgrid hsub
  have hsplit : CutSplit (V := V) p.variances.2.1 p.law := fun b front r rest tail x =>
    hAS V p.variances.2.1 p.law hmeas b front r rest tail x
  have key := hOrd p.levels levels hp.2.2.2.2.1 hgrid.2.2.1
    (by rw [hp.2.2.1, hgrid.1]) (by rw [hp.2.2.2.1, hgrid.2.1]) hsub
    (fun L ↦ (∀ t ∈ L, t ∈ levels) → ∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1,
      ∀ (b : Bond V → ℝ) (x : V → ℝ),
        ({ p with levels := L } : SpinGlass.BP.GRID0.Trial V).transitionLaw b q r x =
          p.transitionLaw b q r x)
    (fun _ q _ r _ b x ↦ rfl)
    (by
      intro pre tail l m u hpair hcover hPG1 hsubG2 q hq r hr b x
      obtain ⟨_, hrest, hcross⟩ := List.pairwise_append.1 hpair
      have hA : ∀ a ∈ pre, a < l := fun a ha ↦ hcross a ha l (by simp)
      obtain ⟨hlm', hrest2⟩ := List.pairwise_cons.1 hrest
      have hlm : l < m := hlm' m (by simp)
      obtain ⟨hmu', hrest3⟩ := List.pairwise_cons.1 hrest2
      have hmu : m < u := hmu' u (by simp)
      have hB : ∀ t ∈ tail, u < t := (List.pairwise_cons.1 hrest3).1
      have hsubG1 : ∀ t ∈ pre ++ l :: u :: tail, t ∈ levels := fun t ht ↦
        hsubG2 t (by simp only [List.mem_append, List.mem_cons] at ht ⊢; tauto)
      rw [single_insert hCDF p hp hI hsplit pre tail l m u hA hB hlm hmu hcover b q r hr.1 x]
      exact hPG1 hsubG1 q hq r hr b x)
  exact key (fun t ht ↦ ht)

end

end SpinGlass.W.GK029
