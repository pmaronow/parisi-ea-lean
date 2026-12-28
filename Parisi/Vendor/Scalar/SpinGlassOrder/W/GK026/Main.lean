-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

namespace SpinGlass.W.GK026

noncomputable section

theorem head_le_of_mem {L : List ℝ} {a x : ℝ} (hp : L.Pairwise (· < ·))
    (ha : L.head? = some a) (hx : x ∈ L) : a ≤ x := by
  cases L with
  | nil => simp at hx
  | cons h t =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_rfl
    · exact ((List.pairwise_cons.1 hp).1 x hx).le

theorem le_last_of_mem {L : List ℝ} {b : ℝ} (hp : L.Pairwise (· < ·))
    (hb : L.getLast? = some b) : ∀ x ∈ L, x ≤ b := by
  induction L with
  | nil => simp
  | cons h t ih =>
    intro x hx
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hb
      subst hb
      rcases List.mem_cons.1 hx with hxh | hx'
      · rw [hxh]
      · simp at hx'
    | cons h2 t2 =>
      rw [List.getLast?_cons_cons] at hb
      have hp' := List.pairwise_cons.1 hp
      have hall : ∀ y ∈ h2 :: t2, y ≤ b := ih hp'.2 hb
      rcases List.mem_cons.1 hx with hxh | hx'
      · rw [hxh]
        exact le_trans (le_of_lt (hp'.1 h2 List.mem_cons_self)) (hall h2 List.mem_cons_self)
      · exact hall x hx'

theorem head_eq_of_min {L : List ℝ} {a : ℝ} (hp : L.Pairwise (· < ·)) (ha : a ∈ L)
    (hmin : ∀ x ∈ L, a ≤ x) : L.head? = some a := by
  cases L with
  | nil => simp at ha
  | cons h t =>
    have hh : a ≤ h := hmin h List.mem_cons_self
    rcases List.mem_cons.1 ha with rfl | hat
    · rfl
    · have := (List.pairwise_cons.1 hp).1 a hat
      exact absurd (lt_of_lt_of_le this hh) (lt_irrefl h)

theorem getLast_eq_of_max {L : List ℝ} {b : ℝ} (hp : L.Pairwise (· < ·)) (hb : b ∈ L)
    (hmax : ∀ x ∈ L, x ≤ b) : L.getLast? = some b := by
  induction L with
  | nil => simp at hb
  | cons h t ih =>
    cases t with
    | nil =>
      rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · simp at hb'
    | cons h2 t2 =>
      rw [List.getLast?_cons_cons]
      have hp' := List.pairwise_cons.1 hp
      rcases List.mem_cons.1 hb with hb' | hb''
      · exfalso
        have h2le : h2 ≤ b := hmax h2 (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hb'] at h2le
        exact absurd h2le (not_le.2 (hp'.1 h2 List.mem_cons_self))
      · exact ih hp'.2 hb'' (fun x hx => hmax x (List.mem_cons_of_mem h hx))

theorem mem_Icc_of_head_getLast {L : List ℝ} {a b x : ℝ} (hp : L.Pairwise (· < ·))
    (ha : L.head? = some a) (hb : L.getLast? = some b) (hx : x ∈ L) : a ≤ x ∧ x ≤ b :=
  ⟨head_le_of_mem hp ha hx, le_last_of_mem hp hb x hx⟩

theorem sort_pairwise_lt (s : Finset ℝ) : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h := (Finset.pairwise_sort s (· ≤ ·)).and (Finset.sort_nodup s (· ≤ ·))
  exact h.imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

theorem main : SpinGlass.BP.GK.RefineValid := by
  intro V _ p hp times htimes
  unfold SpinGlass.BP.GRID0.Trial.Valid SpinGlass.IsTrialGrid at hp
  obtain ⟨hcard, hfeas, h0, h1, hpw, hae⟩ := hp
  have h0mem : (0 : ℝ) ∈ p.levels := List.mem_of_mem_head? (by rw [h0]; rfl)
  have h1mem : (1 : ℝ) ∈ p.levels := List.mem_of_mem_getLast? (by rw [h1]; rfl)

  have hsorted := sort_pairwise_lt (p.levels.toFinset ∪ times.toFinset)
  have hmem : ∀ x, x ∈ (p.levels.toFinset ∪ times.toFinset).sort (· ≤ ·) ↔
      x ∈ p.levels ∨ x ∈ times := by
    intro x
    rw [Finset.mem_sort, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
  have hlev : ∀ x ∈ p.levels, 0 ≤ x ∧ x ≤ 1 :=
    fun x hx => mem_Icc_of_head_getLast hpw h0 h1 hx
  have hbound : ∀ x ∈ (p.levels.toFinset ∪ times.toFinset).sort (· ≤ ·),
      0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rcases (hmem x).1 hx with hx | hx
    · exact hlev x hx
    · exact htimes x hx
  have hhead : ((p.levels.toFinset ∪ times.toFinset).sort (· ≤ ·)).head? = some 0 :=
    head_eq_of_min hsorted ((hmem 0).2 (Or.inl h0mem)) (fun x hx => (hbound x hx).1)
  have hlast : ((p.levels.toFinset ∪ times.toFinset).sort (· ≤ ·)).getLast? = some 1 :=
    getLast_eq_of_max hsorted ((hmem 1).2 (Or.inl h1mem)) (fun x hx => (hbound x hx).2)
  unfold SpinGlass.BP.GRID0.Trial.Valid SpinGlass.IsTrialGrid SpinGlass.BP.GRID0.Trial.refine
  refine ⟨hcard, hfeas, hhead, hlast, hsorted, ?_⟩
  exact hae.mono fun x hx => (hmem _).2 (Or.inl hx)

end

end SpinGlass.W.GK026
