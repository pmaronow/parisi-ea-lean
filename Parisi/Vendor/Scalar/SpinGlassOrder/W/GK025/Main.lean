-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

namespace SpinGlass.W.GK025

noncomputable section

theorem eq_of_pairwise_mem_iff (old new : List ℝ) (hold : old.Pairwise (· < ·))
    (hnew : new.Pairwise (· < ·)) (h : ∀ x, x ∈ old ↔ x ∈ new) : old = new := by
  have hn1 : old.Nodup := hold.imp ne_of_lt
  have hn2 : new.Nodup := hnew.imp ne_of_lt
  exact ((List.perm_ext_iff_of_nodup hn1 hn2).2 h).eq_of_pairwise
    (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (hold.imp le_of_lt) (hnew.imp le_of_lt)

theorem interior_decomp (old new : List ℝ) (hh : old.head? = new.head?)
    (hl : old.getLast? = new.getLast?) (m : ℝ) (hm : m ∈ new) (hmo : m ∉ old) :
    ∃ (pre tail : List ℝ) (l u : ℝ), new = pre ++ l :: m :: u :: tail := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.1 hm
  rcases s.eq_nil_or_concat with rfl | ⟨L, l, hs⟩
  · exfalso
    apply hmo
    cases old with
    | nil => simp at hh
    | cons a old' => simp at hh; simp [hh]
  rw [List.concat_eq_append] at hs
  subst hs
  rcases t with _ | ⟨u, tail⟩
  · exfalso
    apply hmo
    cases old using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton old' a => simp at hl; simp [hl]
  exact ⟨L, tail, l, u, by simp⟩

theorem main_aux (old : List ℝ) (P : List ℝ → Prop) (hP : P old)
    (hstep : ∀ (pre tail : List ℝ) (l m u : ℝ),
      (pre ++ l :: m :: u :: tail).Pairwise (· < ·) →
      (∀ x ∈ old, x ∈ pre ++ l :: u :: tail) →
      P (pre ++ l :: u :: tail) → P (pre ++ l :: m :: u :: tail)) :
    ∀ n (new : List ℝ), new.length ≤ n → new.Pairwise (· < ·) → old.Pairwise (· < ·) →
      old.head? = new.head? → old.getLast? = new.getLast? → (∀ x ∈ old, x ∈ new) → P new := by
  intro n
  induction n with
  | zero =>
    intro new hlen _ hold hh hl hmem
    have hnil : new = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)
    subst hnil
    have : old = [] := by
      cases old with
      | nil => rfl
      | cons a old' => exact absurd (hmem a (by simp)) (by simp)
    subst this
    exact hP
  | succ n ih =>
    intro new hlen hnew hold hh hl hmem
    by_cases hex : ∃ m ∈ new, m ∉ old
    · obtain ⟨m, hm, hmo⟩ := hex
      obtain ⟨pre, tail, l, u, rfl⟩ := interior_decomp old _ hh hl m hm hmo
      have hnew' : (pre ++ l :: u :: tail).Pairwise (· < ·) :=
        hnew.sublist (List.Sublist.append (List.Sublist.refl pre)
          (List.Sublist.cons_cons l (List.sublist_cons_self m (u :: tail))))
      have hmem' : ∀ x ∈ old, x ∈ pre ++ l :: u :: tail := by
        intro x hx
        have hxm : x ≠ m := fun h => hmo (h ▸ hx)
        have := hmem x hx
        simp only [List.mem_append, List.mem_cons] at this ⊢
        rcases this with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd h hxm
        · exact Or.inr (Or.inr h)
      have hhead' : old.head? = (pre ++ l :: u :: tail).head? := by
        rw [hh]
        cases pre with
        | nil => simp
        | cons a pre' => simp
      have hlast' : old.getLast? = (pre ++ l :: u :: tail).getLast? := by
        rw [hl]
        simp
      have hlen' : (pre ++ l :: u :: tail).length ≤ n := by
        simp only [List.length_append, List.length_cons] at hlen ⊢; omega
      have hPnew' := ih (pre ++ l :: u :: tail) hlen' hnew' hold hhead' hlast' hmem'
      exact hstep pre tail l m u hnew (fun x hx => hmem' x hx) hPnew'
    · push Not at hex
      have heq : old = new :=
        eq_of_pairwise_mem_iff old new hold hnew (fun x => ⟨fun h => hmem x h, fun h => hex x h⟩)
      exact heq ▸ hP

theorem main : SpinGlass.BP.GK.OrderedRefinementInduction := by
  intro old new hold hnew hh hl hmem P hP hstep
  exact main_aux old P hP hstep _ new le_rfl hnew hold hh hl hmem

end

end SpinGlass.W.GK025
