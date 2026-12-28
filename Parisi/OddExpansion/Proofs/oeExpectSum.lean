module
public import Parisi.OddExpansion.Statements.Components

namespace Parisi.OddExpansion.Proofs

open Parisi Parisi.Spatial

private theorem evalList_nil {X : Type} (f : X → ℝ) :
    evalList ([] : List (ℝ × X)) f = 0 := by
  simp [evalList]

private theorem evalList_cons {X : Type} (a : ℝ × X) (l : List (ℝ × X)) (f : X → ℝ) :
    evalList (a :: l) f = a.1 * f a.2 + evalList l f := by
  simp [evalList]

private theorem evalList_congr_mem {X : Type} (l : List (ℝ × X)) (f f' : X → ℝ)
    (h : ∀ a ∈ l, f a.2 = f' a.2) :
    evalList l f = evalList l f' := by
  unfold evalList
  congr 1
  apply List.map_congr_left
  intro a ha
  simp only [h a ha]

private theorem sum_evalList {X α : Type} [Fintype α] (c : α → ℝ) (G : X → α → ℝ)
    (l : List (ℝ × X)) :
    ∑ u, c u * evalList l (fun x => G x u) = evalList l (fun x => ∑ u, c u * G x u) := by
  induction l with
  | nil => simp [evalList_nil]
  | cons a l ih =>
    calc ∑ u, c u * evalList (a :: l) (fun x => G x u)
        = ∑ u, (a.1 * (c u * G a.2 u) + c u * evalList l (fun x => G x u)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [evalList_cons]
          ring
      _ = a.1 * ∑ u, c u * G a.2 u + ∑ u, c u * evalList l (fun x => G x u) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = a.1 * ∑ u, c u * G a.2 u + evalList l (fun x => ∑ u, c u * G x u) := by
          rw [ih]
      _ = evalList (a :: l) (fun x => ∑ u, c u * G x u) := by
          rw [evalList_cons]

public theorem oeExpectSum : Parisi.oeExpectSumStatement := by
  intro d L p hL X l n i B f g hf hg hfl
  obtain ⟨q, -, hq⟩ := hL i B n
  have hlhs : expect p i B f = ∑ u, q u * evalList l (fun x => g x (oeExtend u)) := by
    rw [hq f hf]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hfl (oeExtend u)]
  have key : ∑ u, q u * evalList l (fun x => g x (oeExtend u))
      = evalList l (fun x => ∑ u, q u * g x (oeExtend u)) :=
    sum_evalList q (fun x u => g x (oeExtend u)) l
  have hrhs : ∀ a ∈ l, (∑ u, q u * g a.2 (oeExtend u)) = expect p i B (g a.2) :=
    fun a ha => (hq (g a.2) (hg a ha)).symm
  rw [hlhs, key]
  exact evalList_congr_mem l _ _ hrhs

end Parisi.OddExpansion.Proofs
