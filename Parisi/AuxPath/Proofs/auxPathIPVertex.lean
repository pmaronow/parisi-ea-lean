module
public import Parisi.AuxPath.Statements.IPIndex

namespace Parisi.AuxPath.Proofs

open Parisi.AuxPath.IP (vertex)
open OAI.IsingPerceptron (ForestVertex)

private lemma vertex_zero_apply (n : ℕ) (α : Parisi.Cascade.Branches ((0 : Fin (n+1)).val + 1)) :
    vertex (n+1) 0 α = ((Nat.unpair (α 0)).1, (Nat.unpair (α 0)).2, none) := by
  rfl

private lemma vertex_succ_apply (n : ℕ) (j : Fin n)
    (α : Parisi.Cascade.Branches (j.succ.val + 1)) :
    vertex (n+1) j.succ α =
      ((Nat.unpair (α 0)).1, (Nat.unpair (α 0)).2, some (vertex n j (Fin.tail α))) := by
  rfl

private lemma unpair_inj {x y : ℕ} (h : Nat.unpair x = Nat.unpair y) : x = y :=
  calc x = Nat.pair (Nat.unpair x).1 (Nat.unpair x).2 := (Nat.pair_unpair x).symm
    _ = Nat.pair (Nat.unpair y).1 (Nat.unpair y).2 := by rw [h]
    _ = y := Nat.pair_unpair y

private lemma branches_ext {m : ℕ} {α α' : Fin (m+1) → ℕ}
    (h0 : α 0 = α' 0) (ht : Fin.tail α = Fin.tail α') : α = α' := by
  rw [← Fin.cons_self_tail α, ← Fin.cons_self_tail α', h0, ht]

private lemma vertex_surj : ∀ n (x : ForestVertex n),
    ∃ p : (Σ i : Fin n, Parisi.Cascade.Branches (i.val + 1)), vertex n p.1 p.2 = x
  | 0, x => PEmpty.elim x
  | n+1, x => by
    obtain ⟨a, b, o⟩ := x
    cases o with
    | none =>
      exact ⟨⟨0, fun _ => Nat.pair a b⟩,
        (vertex_zero_apply n _).trans (by simp only [Nat.unpair_pair])⟩
    | some v =>
      obtain ⟨⟨j, β⟩, hβ⟩ := vertex_surj n v
      have hβ' : vertex n j β = v := hβ
      exact ⟨⟨j.succ, Fin.cons (Nat.pair a b) β⟩,
        by simp [vertex_succ_apply, Nat.unpair_pair, hβ']⟩

private lemma vertex_inj : ∀ n (p q : Σ i : Fin n, Parisi.Cascade.Branches (i.val + 1)),
    vertex n p.1 p.2 = vertex n q.1 q.2 → p = q
  | 0, p, _, _ => Fin.elim0 p.1
  | n+1, ⟨i, α⟩, ⟨i', α'⟩, h => by
    cases i using Fin.cases with
    | zero =>
      cases i' using Fin.cases with
      | zero =>
        rw [vertex_zero_apply, vertex_zero_apply] at h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h3, -⟩ := Prod.mk.inj h2
        have hα0 : α 0 = α' 0 := unpair_inj (Prod.ext h1 h3)
        have hα : α = α' := branches_ext hα0 (funext fun k => Fin.elim0 k)
        subst hα
        rfl
      | succ j' =>
        rw [vertex_zero_apply, vertex_succ_apply] at h
        simp at h
    | succ j =>
      cases i' using Fin.cases with
      | zero =>
        rw [vertex_succ_apply, vertex_zero_apply] at h
        simp at h
      | succ j' =>
        rw [vertex_succ_apply, vertex_succ_apply] at h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h3, h4⟩ := Prod.mk.inj h2
        have hs := vertex_inj n ⟨j, Fin.tail α⟩ ⟨j', Fin.tail α'⟩ (Option.some.inj h4)
        obtain ⟨rfl, ht⟩ := Sigma.mk.inj_iff.mp hs
        have hα0 : α 0 = α' 0 := unpair_inj (Prod.ext h1 h3)
        have hα : α = α' := branches_ext hα0 (eq_of_heq ht)
        subst hα
        rfl

public theorem auxPathIPVertex : Parisi.auxPathIPVertexStatement := by
  intro n
  refine ⟨?_, ?_⟩
  · intro p q h
    exact vertex_inj n p q h
  · intro x
    exact vertex_surj n x

end Parisi.AuxPath.Proofs
