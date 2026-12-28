-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK030

open MeasureTheory Set
open SpinGlass SpinGlass.BP

theorem list_decomp {M : List ℝ} (hM : M.Pairwise (· < ·)) {r s : ℝ} (hr : r ∈ M) (hs : s ∈ M)
    (hrs : r < s) :
    ∃ A C D : List ℝ, M = A ++ r :: (C ++ s :: D) ∧ (∀ a ∈ A, a < r) ∧
      (∀ c ∈ C, r < c ∧ c < s) ∧ (∀ d ∈ D, s < d) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hr
  rw [List.pairwise_append, List.pairwise_cons] at hM
  obtain ⟨-, ⟨hrB, hBp⟩, hAB⟩ := hM
  have hB : s ∈ B := by
    rcases List.mem_append.1 hs with h | h
    · exact absurd (hAB s h r (List.mem_cons_self)) (not_lt.2 hrs.le)
    · rcases List.mem_cons.1 h with h | h
      · exact absurd hrs (h ▸ lt_irrefl r)
      · exact h
  obtain ⟨C, D, rfl⟩ := List.append_of_mem hB
  rw [List.pairwise_append, List.pairwise_cons] at hBp
  obtain ⟨hCp, ⟨hsD, hDp⟩, hCsD⟩ := hBp
  refine ⟨A, C, D, rfl, fun a ha => hAB a ha r List.mem_cons_self, fun c hc => ⟨hrB c (List.mem_append_left _ hc), hCsD c hc s List.mem_cons_self⟩, fun d hd => hsD d hd⟩

theorem filter_true_of {l : List ℝ} {p : ℝ → Bool} (h : ∀ x ∈ l, p x = true) : l.filter p = l :=
  List.filter_eq_self.2 h

theorem filter_false_of {l : List ℝ} {p : ℝ → Bool} (h : ∀ x ∈ l, p x = false) :
    l.filter p = [] :=
  List.filter_eq_nil_iff.2 (fun x hx ↦ by simp [h x hx])

theorem filter_blocks {M : List ℝ} (hM : M.Pairwise (· < ·)) {q r s : ℝ} (hqr : q < r)
    (hrs : r < s) (hr : r ∈ M) (hs : s ∈ M) :
    ∃ A C D : List ℝ, M = A ++ r :: (C ++ s :: D) ∧
      M.filter (fun t ↦ q < t ∧ t < r) = A.filter (fun t ↦ q < t) ∧
      M.filter (fun t ↦ r < t ∧ t < s) = C ∧
      M.filter (fun t ↦ q < t ∧ t < s) = A.filter (fun t ↦ q < t) ++ r :: C ∧
      M.filter (fun t ↦ r < t) = C ++ s :: D ∧
      M.filter (fun t ↦ s < t) = D := by
  obtain ⟨A, C, D, hMeq, hA, hC, hD⟩ := list_decomp hM hr hs hrs
  have hXgt : ∀ x ∈ C ++ s :: D, r < x := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (hC x hx).1
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hrs
      · exact lt_trans hrs (hD x hx)
  have hXlt : ∀ x ∈ C, x < s := fun x hx ↦ (hC x hx).2
  have hAq : ∀ x ∈ A, decide (q < x ∧ x < r) = decide (q < x) := fun x hx ↦ by
    simp [hA x hx]
  have hA' : ∀ x ∈ A, decide (q < x ∧ x < s) = decide (q < x) := fun x hx ↦ by
    have := hA x hx
    simp [this.trans hrs]
  have hA0 : ∀ x ∈ A, decide (r < x ∧ x < s) = false := fun x hx ↦ by
    have := hA x hx
    simp only [decide_eq_false_iff_not, not_and, not_lt]
    intro h; linarith
  have hA1 : ∀ x ∈ A, decide (r < x) = false := fun x hx ↦ by
    have := hA x hx
    simp only [decide_eq_false_iff_not, not_lt]
    exact this.le
  have hA2 : ∀ x ∈ A, decide (s < x) = false := fun x hx ↦ by
    have := hA x hx
    simp only [decide_eq_false_iff_not, not_lt]
    linarith
  subst hMeq
  refine ⟨A, C, D, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.filter_append, List.filter_cons_of_neg (p := fun t ↦ decide (q < t ∧ t < r)) (by simp),
      filter_false_of (p := fun t ↦ decide (q < t ∧ t < r)) (l := C ++ s :: D) (fun x hx ↦ by
        have := hXgt x hx
        simp only [decide_eq_false_iff_not, not_and, not_lt]
        intro _; exact this.le), List.append_nil]
    exact List.filter_congr hAq
  · have hCt : ∀ x ∈ C, decide (r < x ∧ x < s) = true := fun x hx ↦ by
      simp [(hC x hx).1, (hC x hx).2]
    have hDf : ∀ x ∈ s :: D, decide (r < x ∧ x < s) = false := fun x hx ↦ by
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · have := hD x hx
        simp only [decide_eq_false_iff_not, not_and, not_lt]
        intro _; exact this.le
    rw [List.filter_append, filter_false_of hA0, List.nil_append,
      List.filter_cons_of_neg (p := fun t ↦ decide (r < t ∧ t < s)) (by simp),
      List.filter_append, filter_true_of hCt, filter_false_of hDf, List.append_nil]
  · have hCt : ∀ x ∈ C, decide (q < x ∧ x < s) = true := fun x hx ↦ by
      have := hC x hx
      simp [hqr.trans this.1, this.2]
    have hDf : ∀ x ∈ s :: D, decide (q < x ∧ x < s) = false := fun x hx ↦ by
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · have := hD x hx
        simp only [decide_eq_false_iff_not, not_and, not_lt]
        intro _; exact this.le
    rw [List.filter_append, List.filter_congr hA', List.filter_cons_of_pos (p := fun t ↦ decide (q < t ∧ t < s)) (by simp [hqr, hrs]),
      List.filter_append, filter_true_of hCt, filter_false_of hDf, List.append_nil]
  · have hCt : ∀ x ∈ C, decide (r < x) = true := fun x hx ↦ by
      simp [(hC x hx).1]
    rw [List.filter_append, filter_false_of hA1, List.nil_append,
      List.filter_cons_of_neg (p := fun t ↦ decide (r < t)) (by simp),
      List.filter_append, filter_true_of hCt,
      List.filter_cons_of_pos (p := fun t ↦ decide (r < t)) (by simp [hrs]),
      filter_true_of (l := D) (p := fun t ↦ decide (r < t)) (fun x hx ↦ by
        have := hD x hx
        simp [hrs.trans this])]
  · have hCf : ∀ x ∈ C, decide (s < x) = false := fun x hx ↦ by
      have := hC x hx
      simp only [decide_eq_false_iff_not, not_lt]
      exact this.2.le
    rw [List.filter_append, filter_false_of hA2, List.nil_append,
      List.filter_cons_of_neg (p := fun t ↦ decide (s < t)) (by simp [hrs.le]),
      List.filter_append, filter_false_of hCf,
      List.filter_cons_of_neg (p := fun t ↦ decide (s < t)) (by simp),
      List.nil_append, filter_true_of (p := fun t ↦ decide (s < t)) (fun x hx ↦ by
        have := hD x hx
        simp [this])]

theorem transition_cut {V : Type} [Fintype V] (p : GRID0.Trial V) (hSplit : GK.TransitionAlongSplit)
    (hsorted : p.levels.Pairwise (· < ·))
    (hMeas : ∀ (tail levels : List ℝ), Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦
      GRID0.transitionLawAlong bx.1 p.variances.2.1 p.law tail levels bx.2))
    {q r s : ℝ} (hqr : q < r) (hrs : r < s) (hr : r ∈ p.levels) (hs : s ∈ p.levels)
    (b : Bond V → ℝ) (x : V → ℝ) :
    (p.transitionLaw b q r x).bind (p.transitionLaw b r s) = p.transitionLaw b q s x := by
  obtain ⟨A, C, D, -, h1, h2, h3, h4, h5⟩ := filter_blocks hsorted hqr hrs hr hs
  have hseg1 : p.segment q r = (q :: A.filter (fun t ↦ q < t)) ++ [r] := by
    simp only [GRID0.Trial.segment, hqr.ne, ↓reduceIte, h1]
  have hseg2 : p.segment r s = r :: (C ++ [s]) := by
    simp only [GRID0.Trial.segment, hrs.ne, ↓reduceIte, h2, List.cons_append]
  have hseg3 : p.segment q s = (q :: A.filter (fun t ↦ q < t)) ++ r :: (C ++ [s]) := by
    simp only [GRID0.Trial.segment, (hqr.trans hrs).ne, ↓reduceIte, h3, List.cons_append]
    simp
  have htail1 : p.tailAt r = (C ++ [s]) ++ D := by
    unfold GRID0.Trial.tailAt
    rw [h4]
    simp
  have htail2 : p.tailAt s = D := by
    unfold GRID0.Trial.tailAt
    exact h5
  unfold GRID0.Trial.transitionLaw
  rw [hseg1, hseg2, hseg3, htail1, htail2]
  exact hSplit V _ _ (hMeas) b _ r _ D x

theorem main : SpinGlass.BP.GK.TransitionComposition := by
  intro hRefine hSplit V _ p hp hStable hMeas q hq r hr s hs b x
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hq.1 hr.1, hr.2⟩
  have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hr01.1 hs.1, hs.2⟩
  by_cases hqr : q = r
  · subst hqr
    have h0 : p.transitionLaw b q q x = MeasureTheory.Measure.dirac x := by
      simp [GRID0.Trial.transitionLaw, GRID0.Trial.segment, GRID0.transitionLawAlong]
    have hmeas : Measurable (fun y : V → ℝ ↦ p.transitionLaw b q s y) :=
      (hMeas (p.tailAt s) (p.segment q s)).comp (measurable_const.prodMk measurable_id)
    rw [h0, MeasureTheory.Measure.dirac_bind hmeas]
  by_cases hrs : r = s
  · subst hrs
    have h1 : p.transitionLaw b r r = MeasureTheory.Measure.dirac := funext fun y ↦ by
      simp [GRID0.Trial.transitionLaw, GRID0.Trial.segment, GRID0.transitionLawAlong]
    rw [h1, MeasureTheory.Measure.bind_dirac]
  have hqr' : q < r := lt_of_le_of_ne hr.1 hqr
  have hrs' : r < s := lt_of_le_of_ne hs.1 hrs
  have hvalid : (p.refine [r, s]).Valid := by
    refine hRefine V p hp [r, s] ?_
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hr01
    · exact (List.mem_singleton.1 ht) ▸ hs01
  have hsub : ∀ t ∈ p.levels, t ∈ (p.refine [r, s]).levels := by
    intro t ht
    simp [GRID0.Trial.refine, ht]
  have hrL : r ∈ (p.refine [r, s]).levels := by
    simp [GRID0.Trial.refine]
  have hsL : s ∈ (p.refine [r, s]).levels := by
    simp [GRID0.Trial.refine]
  have hstab := hStable (p.refine [r, s]).levels hvalid.2.2 hsub
  have hsorted : (p.refine [r, s]).levels.Pairwise (· < ·) := hvalid.2.2.2.2.1
  have hsq : s ∈ Set.Icc q 1 := ⟨(hqr'.trans hrs').le, hs.2⟩
  have e1 := hstab q hq r hr b x
  have e2 : p.transitionLaw b r s = (p.refine [r, s]).transitionLaw b r s :=
    funext fun y ↦ (hstab r hr01 s hs b y).symm
  have e3 := hstab q hq s hsq b x
  rw [e2, ← e1, ← e3]
  exact transition_cut (p.refine [r, s]) hSplit hsorted hMeas hqr' hrs' hrL hsL b x

end SpinGlass.W.GK030
