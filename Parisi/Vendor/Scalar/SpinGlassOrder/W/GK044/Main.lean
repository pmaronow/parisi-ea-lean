-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

namespace SpinGlass.W.GK044

open SpinGlass SpinGlass.BP.GK SpinGlass.BP.GRID0

noncomputable section

variable {V : Type} [Fintype V]

def segL (L : List ℝ) (q r : ℝ) : List ℝ :=
  if q = r then [q] else q :: L.filter (fun t ↦ q < t ∧ t < r) ++ [r]

def gfun (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) (L : List ℝ) (q r : ℝ)
    (f : (Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V → ℝ) (y : V → ℝ) : ℝ :=
  gridHistoryMean b c ν (L.filter (fun t ↦ r < t))
    (fun z ↦ gridContinuationMean b c ν (fun σ ↦ f (b, y, z, σ)) (r :: L.filter (fun t ↦ r < t)) z)
    (segL L q r) y

def cutRHS (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) (L : List ℝ) (q r : ℝ)
    (f : (Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V → ℝ) (x : V → ℝ) : ℝ :=
  gridHistoryMean b c ν (L.filter (fun s ↦ q < s)) (fun y ↦ gfun b c ν L q r f y)
    (L.filter (fun s ↦ s < q) ++ [q]) x

theorem recordedPathMean_const (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (h : Config V → ℝ) : ∀ (M : List ℝ) (y : V → ℝ),
    recordedPathMean b c ν M (fun _ σ ↦ h σ) y = gridContinuationMean b c ν h M y
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: r :: M, y => by
    simp only [recordedPathMean, gridContinuationMean]
    congr 1
    funext z
    exact recordedPathMean_const b c ν h (r :: M) z

theorem filter_split_eq {L : List ℝ} (hL : L.Pairwise (· < ·)) {q : ℝ} (hq : q ∈ L) :
    L.filter (fun s ↦ s < q) ++ [q] ++ L.filter (fun r ↦ q < r) = L := by
  induction L with
  | nil => simp at hq
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    rcases List.mem_cons.1 hq with hqa | hq'
    · rw [hqa]
      have h1 : L.filter (fun s ↦ s < a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        have := hL.1 t ht
        simp only [decide_eq_true_eq, not_lt]
        exact this.le
      have h2 : L.filter (fun r ↦ a < r) = L := by
        rw [List.filter_eq_self]
        intro t ht
        simpa using hL.1 t ht
      have e1 : (a :: L).filter (fun s ↦ s < a) = [] := by
        simp [h1]
      have e2 : (a :: L).filter (fun r ↦ a < r) = L := by
        simp [h2]
      rw [e1, e2]
      simp
    · have hlt : a < q := hL.1 q hq'
      have hnot : ¬ q < a := not_lt.2 hlt.le
      have ih' := ih hL.2 hq'
      have e1 : (a :: L).filter (fun s ↦ s < q) = a :: L.filter (fun s ↦ s < q) := by
        simp [hlt]
      have e2 : (a :: L).filter (fun r ↦ q < r) = L.filter (fun r ↦ q < r) := by
        simp [hnot]
      rw [e1, e2, List.cons_append, List.cons_append, ih']

theorem filter_lt_head {m : ℝ} {M : List ℝ} (hL : (m :: M).Pairwise (· < ·)) :
    (m :: M).filter (fun s ↦ s < m) = [] := by
  rw [List.pairwise_cons] at hL
  rw [List.filter_eq_nil_iff]
  intro t ht
  rcases List.mem_cons.1 ht with rfl | ht'
  · simp
  · have := hL.1 t ht'
    simp only [decide_eq_true_eq, not_lt]
    exact this.le

theorem filter_gt_head {m : ℝ} {M : List ℝ} (hL : (m :: M).Pairwise (· < ·)) :
    (m :: M).filter (fun s ↦ m < s) = M := by
  rw [List.pairwise_cons] at hL
  have h2 : M.filter (fun s ↦ m < s) = M := by
    rw [List.filter_eq_self]
    intro t ht
    simpa using hL.1 t ht
  simp [h2]

theorem segL_cons_of_lt (a : ℝ) (L : List ℝ) {q r : ℝ} (haq : a < q) :
    segL (a :: L) q r = segL L q r := by
  have hnot : ¬ (q < a ∧ a < r) := fun h ↦ absurd h.1 (not_lt.2 haq.le)
  unfold segL
  split_ifs
  · rfl
  · simp [hnot]

theorem segL_append_filter {m : ℝ} {M : List ℝ} (hL : (m :: M).Pairwise (· < ·)) {r : ℝ}
    (hr : r ∈ m :: M) :
    segL (m :: M) m r ++ (m :: M).filter (fun t ↦ r < t) = m :: M := by
  rcases eq_or_ne m r with rfl | hne
  · unfold segL
    rw [ite_eq_left rfl, filter_gt_head hL]
    rfl
  · have hlt : m < r := by
      rcases List.mem_cons.1 hr with h | h
      · exact absurd h.symm hne
      · exact (List.pairwise_cons.1 hL).1 r h
    have hsplit := filter_split_eq hL hr
    have hF : (m :: M).filter (fun t ↦ m < t ∧ t < r) = M.filter (fun t ↦ t < r) := by
      have h1 : (m :: M).filter (fun t ↦ m < t ∧ t < r) = M.filter (fun t ↦ m < t ∧ t < r) := by
        simp
      rw [h1]
      apply List.filter_congr
      intro t ht
      have hmt : m < t := (List.pairwise_cons.1 hL).1 t ht
      simp [hmt]
    have hlow : (m :: M).filter (fun s ↦ s < r) = m :: M.filter (fun s ↦ s < r) := by
      simp [hlt]
    rw [hlow, List.cons_append] at hsplit
    have hlist : M.filter (fun s ↦ s < r) ++ [r] ++ (m :: M).filter (fun t ↦ r < t) = M := by
      have := (List.cons.inj hsplit).2
      exact this
    unfold segL
    rw [ite_eq_right hne, hF, List.cons_append, List.cons_append, hlist]

theorem segL_cons_head {a l1 : ℝ} {R : List ℝ} (hL : (a :: l1 :: R).Pairwise (· < ·)) {r : ℝ}
    (hr : r ∈ l1 :: R) : segL (a :: l1 :: R) a r = a :: segL (l1 :: R) l1 r := by
  have hA : ∀ t ∈ l1 :: R, a < t := (List.pairwise_cons.1 hL).1
  have hal : a < r := hA r hr
  have hne : a ≠ r := hal.ne
  have hL' : (l1 :: R).Pairwise (· < ·) := (List.pairwise_cons.1 hL).2
  rcases eq_or_ne l1 r with rfl | hne1
  · have hnil : (a :: l1 :: R).filter (fun t ↦ a < t ∧ t < l1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht'
      · simp
      · rcases List.mem_cons.1 ht' with rfl | ht''
        · simp
        · have := (List.pairwise_cons.1 hL').1 t ht''
          simp only [decide_eq_true_eq, not_and, not_lt]
          intro _
          exact this.le
    unfold segL
    rw [ite_eq_right hne, ite_eq_left rfl, hnil]
    rfl
  · have hl1 : l1 < r := by
      rcases List.mem_cons.1 hr with h | h
      · exact absurd h.symm hne1
      · exact (List.pairwise_cons.1 hL').1 r h
    have hFe : (a :: l1 :: R).filter (fun t ↦ a < t ∧ t < r) =
        l1 :: (l1 :: R).filter (fun t ↦ l1 < t ∧ t < r) := by
      have hal1 : a < l1 := hA l1 (List.mem_cons_self)
      simp only [List.filter_cons]
      simp [hal1, hl1]
      apply List.filter_congr
      intro t ht
      have h1 : l1 < t := (List.pairwise_cons.1 hL').1 t ht
      have h2 : a < t := hA t (List.mem_cons_of_mem _ ht)
      simp [h1, h2]
    unfold segL
    rw [ite_eq_right hne, ite_eq_right hne1, hFe]
    rfl

theorem cons_of_append_eq {E S : List ℝ} {l : ℝ} {M : List ℝ} (hE : E ≠ []) (h : E ++ S = l :: M) :
    ∃ E'', E = l :: E'' ∧ E'' ++ S = M := by
  cases E with
  | nil => exact absurd rfl hE
  | cons e E'' =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact ⟨E'', by rw [h.1], h.2⟩

theorem cutRHS_head {m : ℝ} {M : List ℝ} (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter)
    (hL : (m :: M).Pairwise (· < ·)) (r : ℝ)
    (f : (Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V → ℝ) (x : V → ℝ) :
    cutRHS b c ν (m :: M) m r f x = gfun b c ν (m :: M) m r f x := by
  unfold cutRHS
  rw [filter_lt_head hL]
  rfl

theorem segL_shape (m : ℝ) (M : List ℝ) (r : ℝ) : ∃ M', segL (m :: M) m r = m :: M' := by
  unfold segL
  split_ifs
  · exact ⟨[], rfl⟩
  · exact ⟨_, rfl⟩

theorem gfun_cons (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) (a : ℝ) (L : List ℝ) {q r : ℝ}
    (haq : a < q) (har : a ≤ r)
    (f : (Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V → ℝ) (y : V → ℝ) :
    gfun b c ν (a :: L) q r f y = gfun b c ν L q r f y := by
  have hT : (a :: L).filter (fun t ↦ r < t) = L.filter (fun t ↦ r < t) := by
    simp [not_lt.2 har]
  unfold gfun
  rw [segL_cons_of_lt a L haq, hT]

theorem gfun_head_step (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) {a l1 : ℝ} {R : List ℝ}
    (hL : (a :: l1 :: R).Pairwise (· < ·)) {r : ℝ} (hr : r ∈ l1 :: R)
    (f : (Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V → ℝ) (x : V → ℝ) :
    gfun b c ν (a :: l1 :: R) a r f x =
      tiltedGridStep b c ν a l1 R x
        (fun y ↦ gfun b c ν (l1 :: R) l1 r (fun p ↦ f (p.1, x, p.2.2.1, p.2.2.2)) y) := by
  have hA : ∀ t ∈ l1 :: R, a < t := (List.pairwise_cons.1 hL).1
  have hL' : (l1 :: R).Pairwise (· < ·) := (List.pairwise_cons.1 hL).2
  have hT : (a :: l1 :: R).filter (fun t ↦ r < t) = (l1 :: R).filter (fun t ↦ r < t) := by
    simp [List.filter_cons, not_lt.2 (hA r hr).le]
  have hMT := segL_append_filter hL' hr
  obtain ⟨M', hM'⟩ := segL_shape l1 R r
  rw [hM', List.cons_append] at hMT
  have hMT' : M' ++ (l1 :: R).filter (fun t ↦ r < t) = R := (List.cons.inj hMT).2
  unfold gfun
  rw [segL_cons_head hL hr, hT, hM', gridHistoryMean, hMT']

theorem twoCuts_list (c : ℝ) (ν : OrderParameter) :
    ∀ (L : List ℝ), L.Pairwise (· < ·) → ∀ (i j : Fin L.length), i ≤ j →
    ∀ (b : Bond V → ℝ) (x : V → ℝ) (f : (Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V → ℝ),
      recordedPathMean b c ν L (fun ys σ ↦ f (b, ys i, ys j, σ)) x =
        cutRHS b c ν L L[i] L[j] f x := by
  intro L
  induction L with
  | nil => intro _ i; exact i.elim0
  | cons a L ih =>
    intro hL i j hij b x f
    rcases L with _ | ⟨l1, R⟩
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      simp [recordedPathMean, cutRHS, gfun, gridHistoryMean, gridContinuationMean, segL]
    · have hL' : (l1 :: R).Pairwise (· < ·) := (List.pairwise_cons.1 hL).2
      have hA : ∀ t ∈ l1 :: R, a < t := (List.pairwise_cons.1 hL).1
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          show recordedPathMean b c ν (a :: l1 :: R) (fun ys σ ↦ f (b, ys 0, ys 0, σ)) x =
            cutRHS b c ν (a :: l1 :: R) a a f x
          have hseg : segL (a :: l1 :: R) a a = [a] := by unfold segL; simp
          rw [cutRHS_head b c ν hL a f x]
          unfold gfun
          rw [hseg, filter_gt_head hL]
          simp only [gridHistoryMean]
          rw [gridContinuationMean]
          simp only [recordedPathMean, Fin.cons_zero]
          congr 1
          funext y
          exact recordedPathMean_const b c ν (fun σ ↦ f (b, x, x, σ)) (l1 :: R) y
        | succ j' =>
          have hr : (l1 :: R)[j'] ∈ l1 :: R := List.getElem_mem _
          show recordedPathMean b c ν (a :: l1 :: R) (fun ys σ ↦ f (b, ys 0, ys j'.succ, σ)) x =
            cutRHS b c ν (a :: l1 :: R) a ((l1 :: R)[j']) f x
          rw [cutRHS_head b c ν hL ((l1 :: R)[j']) f x, gfun_head_step b c ν hL hr f x]
          simp only [recordedPathMean, Fin.cons_zero, Fin.cons_succ]
          congr 1
          funext y
          have h := ih hL' 0 j' (Fin.zero_le _) b y (fun p ↦ f (p.1, x, p.2.2.1, p.2.2.2))
          exact h.trans (cutRHS_head b c ν hL' _ _ y)
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact absurd hij (by simp)
        | succ j' =>
          have hij' : i' ≤ j' := Fin.succ_le_succ_iff.1 hij
          have key := ih hL' i' j' hij' b
          show recordedPathMean b c ν (a :: l1 :: R) (fun ys σ ↦ f (b, ys i'.succ, ys j'.succ, σ)) x =
            cutRHS b c ν (a :: l1 :: R) ((l1 :: R)[i']) ((l1 :: R)[j']) f x
          generalize hq : (l1 :: R)[i'] = q at key ⊢
          generalize hr : (l1 :: R)[j'] = r at key ⊢
          have hqmem : q ∈ l1 :: R := by rw [← hq]; exact List.getElem_mem _
          have hAq : a < q := by rw [← hq]; exact hA _ (List.getElem_mem _)
          have har : a ≤ r := by rw [← hr]; exact (hA _ (List.getElem_mem _)).le
          have hnot : ¬ q < a := not_lt.2 hAq.le
          have hS : (a :: l1 :: R).filter (fun s ↦ q < s) = (l1 :: R).filter (fun s ↦ q < s) := by
            simp [List.filter_cons, hnot]
          have hLow : (a :: l1 :: R).filter (fun s ↦ s < q) =
              a :: (l1 :: R).filter (fun s ↦ s < q) := by
            simp [List.filter_cons, hAq]
          obtain ⟨E'', hE, hR⟩ := cons_of_append_eq (by simp) (filter_split_eq hL' hqmem)
          unfold cutRHS
          rw [hS, hLow, List.cons_append, hE, gridHistoryMean, hR]
          simp only [recordedPathMean, Fin.cons_succ]
          congr 1
          funext y
          rw [key y]
          unfold cutRHS
          rw [hE]
          simp only [gfun_cons b c ν a (l1 :: R) hAq har]

theorem main : SpinGlass.BP.GK.RecordedPathTwoCuts := by
  intro V _ p hp i j hij b x f
  obtain ⟨_, _, hP, _⟩ := hp.2.2
  exact twoCuts_list p.variances.2.1 p.law p.levels hP i j hij b x f

end

end SpinGlass.W.GK044
