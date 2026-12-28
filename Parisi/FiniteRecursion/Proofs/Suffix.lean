module
public import Parisi.FiniteRecursion.Statements.Scalar

namespace Parisi.FiniteRecursion.Proofs

open Parisi.FiniteRecursion Parisi.Cascade
open MeasureTheory Set

private lemma suffix_nil_snd (p : Parameters) (ν : OrderLaw) :
    (suffix p ν []).2 = terminal := rfl

private lemma suffix_nil_fst (p : Parameters) (ν : OrderLaw) :
    (suffix p ν []).1 = 1 := rfl

private lemma iic_eq_setOf (a : UnitQ) : Iic a = {x : UnitQ | x.val ≤ a.val} := by
  ext x
  exact Iff.rfl

private lemma real_iic (ν : OrderLaw) (a : UnitQ) :
    ν.toMeasure.real (Iic a) = cumulative ν a.val := by
  rw [iic_eq_setOf]
  rfl

private lemma cell_real (hCell : CellRuleStatement) (p : Parameters) (ν : OrderLaw)
    (hfin : finiteLaw ν) (a : UnitQ) (u : ℝ) (hu : u ≤ 1) (hau : a.val ≤ u)
    (hnm : ∀ s ∈ Ico a.val u, cumulative ν s = cumulative ν a.val) :
    value p ν a.val = smooth (ν.toMeasure.real (Iic a)) (p.t * (u - a.val)) (value p ν u) := by
  rw [real_iic]
  exact hCell p ν hfin a.val u (cumulative ν a.val) a.2.1 hau hu hnm

private lemma suffix_value (hTerm : ScalarTerminalStatement) (hCell : CellRuleStatement)
    (hNoMass : NoMassStatement) (p : Parameters) (ν : OrderLaw) (hfin : finiteLaw ν) :
    ∀ L : List UnitQ, L.Pairwise (· < ·) →
      (∀ᵐ y ∂ν.toMeasure, y.val < (suffix p ν L).1 ∨ y ∈ L) →
      (suffix p ν L).2 = value p ν (suffix p ν L).1 := by
  intro L
  induction L with
  | nil =>
    intro _ _
    show terminal = value p ν 1
    exact (hTerm p ν).symm
  | cons a L ih =>
    intro hL hae
    have hL' : (∀ c ∈ L, a < c) ∧ L.Pairwise (· < ·) := List.pairwise_cons.mp hL
    cases L with
    | nil =>
      show smooth (ν.toMeasure.real (Iic a)) (p.t * (1 - a.val)) terminal = value p ν a.val
      have hnm : ∀ s ∈ Ico a.val (1 : ℝ), cumulative ν s = cumulative ν a.val := by
        refine hNoMass ν a.val 1 (hae.mono fun y hy => ?_)
        rcases hy with h | h
        · have h' : y.val < a.val := h
          exact Or.inl h'.le
        · rw [List.mem_singleton] at h
          exact Or.inl (le_of_eq (congrArg Subtype.val h))
      have hc := cell_real hCell p ν hfin a 1 le_rfl a.2.2 hnm
      rw [hc, hTerm p ν]
    | cons b L =>
      have hlt : a.val < b.val := hL'.1 b (by simp)
      have hbl : ∀ c ∈ L, b.val < c.val := fun c hc => (List.pairwise_cons.mp hL'.2).1 c hc
      have hae' : ∀ᵐ y ∂ν.toMeasure, y.val < (suffix p ν (b :: L)).1 ∨ y ∈ b :: L := by
        refine hae.mono fun y hy => ?_
        rcases hy with h | h
        · have h' : y.val < a.val := h
          exact Or.inl (lt_trans h' hlt)
        · rcases List.mem_cons.mp h with h1 | h1
          · have h2 : y.val = a.val := congrArg Subtype.val h1
            exact Or.inl (by rw [h2]; exact hlt)
          · exact Or.inr h1
      have ih_val : (suffix p ν (b :: L)).2 = value p ν b.val := ih hL'.2 hae'
      have hmono : ∀ᵐ y ∂ν.toMeasure, y.val ≤ a.val ∨ b.val ≤ y.val := by
        refine hae.mono fun y hy => ?_
        rcases hy with h | h
        · have h' : y.val < a.val := h
          exact Or.inl h'.le
        · rcases List.mem_cons.mp h with h1 | h1
          · have h2 : y.val = a.val := congrArg Subtype.val h1
            exact Or.inl h2.le
          · rcases List.mem_cons.mp h1 with h2 | h2
            · have h3 : y.val = b.val := congrArg Subtype.val h2
              exact Or.inr h3.ge
            · exact Or.inr (hbl y h2).le
      have hnm : ∀ s ∈ Ico a.val b.val, cumulative ν s = cumulative ν a.val :=
        hNoMass ν a.val b.val hmono
      have hc := cell_real hCell p ν hfin a b.val b.2.2 hlt.le hnm
      have e1 : (suffix p ν (b :: L)).1 = b.val := rfl
      have hs : (suffix p ν (a :: b :: L)).2 =
          smooth (ν.toMeasure.real (Iic a)) (p.t * (b.val - a.val)) (value p ν b.val) := by
        show smooth (ν.toMeasure.real (Iic a)) (p.t * ((suffix p ν (b :: L)).1 - a.val))
          (suffix p ν (b :: L)).2 = _
        rw [e1, ih_val]
      show (suffix p ν (a :: b :: L)).2 = value p ν a.val
      rw [hs, hc]

public theorem Suffix : Parisi.FiniteRecursion.SuffixStatement := by
  intro hTerm hCell hNoMass p ν hfin L hL hae
  exact suffix_value hTerm hCell hNoMass p ν hfin L hL hae

end Parisi.FiniteRecursion.Proofs
