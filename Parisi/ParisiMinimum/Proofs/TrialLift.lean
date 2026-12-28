module
public import Parisi.ParisiMinimum.Statements.Grid
public import Mathlib.Data.List.Pairwise
public import Mathlib.Order.Interval.Set.ProjIcc

namespace Parisi.ParisiMinimum.Proofs

open Set

private lemma le_of_head_lt (L : List ℝ) (a : ℝ) (h : L.head? = some a)
    (hp : L.Pairwise (· < ·)) : ∀ x ∈ L, a ≤ x := by
  cases L with
  | nil => simp at h
  | cons a' t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hp).1 x hx')

private lemma le_of_head_gt (L : List ℝ) (b : ℝ) (h : L.head? = some b)
    (hp : L.Pairwise (· > ·)) : ∀ x ∈ L, x ≤ b := by
  cases L with
  | nil => simp at h
  | cons b' t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hp).1 x hx')

private lemma le_last_of_lt (L : List ℝ) (b : ℝ) (h : L.getLast? = some b)
    (hp : L.Pairwise (· < ·)) : ∀ x ∈ L, x ≤ b := by
  have hr : L.reverse.head? = some b := by
    rw [List.head?_reverse]
    exact h
  have hp' : L.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hp
  intro x hx
  exact le_of_head_gt L.reverse b hr hp' x (List.mem_reverse.mpr hx)

private lemma mem_Icc_of_trial (L : List ℝ) (h0 : L.head? = some 0)
    (h1 : L.getLast? = some 1) (hp : L.Pairwise (· < ·)) :
    ∀ x ∈ L, x ∈ Icc (0 : ℝ) 1 :=
  fun x hx => ⟨le_of_head_lt L 0 h0 hp x hx, le_last_of_lt L 1 h1 hp x hx⟩

public theorem TrialLift : Parisi.ParisiMinimum.TrialLiftStatement := by
  intro ν L hL
  obtain ⟨h0, h1, hp, hae⟩ := hL
  have hI := mem_Icc_of_trial L h0 h1 hp
  have hmap : (L.map (fun x : ℝ => Set.projIcc (0 : ℝ) 1 zero_le_one x)).map Subtype.val = L := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    apply List.map_congr_left
    intro x hx
    simp [Set.projIcc_of_mem _ (hI x hx)]
  refine ⟨L.map (fun x : ℝ => Set.projIcc (0 : ℝ) 1 zero_le_one x), hmap, ?_, ?_⟩
  · have hpg : ((L.map (fun x : ℝ => Set.projIcc (0 : ℝ) 1 zero_le_one x)).map Subtype.val).Pairwise
        (· < ·) := by
      rw [hmap]
      exact hp
    have hsub := List.pairwise_map.mp hpg
    exact hsub
  · filter_upwards [hae] with q hq
    have hq' : Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ) = q := by
      rw [Set.projIcc_of_mem _ q.property]
    rw [← hq']
    exact List.mem_map_of_mem hq

end Parisi.ParisiMinimum.Proofs
