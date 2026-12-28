module
public import Parisi.Profile.Statements.Columns

namespace Parisi.Profile.Proofs

open Parisi

private lemma surj_edge (V : Type) (i : V) (e : Sym2 V) (he : ¬ e.IsDiag) :
    ∃ p : ProfileParts i, profileColumn i p = (Sum.inr ⟨e, he⟩ : Features V) := by
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.mpr h)
    by_cases ha : a = i
    · refine ⟨Sum.inr (Sum.inr ⟨b, fun hb => hab (ha.trans hb.symm)⟩), ?_⟩
      refine congrArg Sum.inr (Subtype.ext ?_)
      show s(i, b) = s(a, b)
      rw [ha]
    · by_cases hb : b = i
      · refine ⟨Sum.inr (Sum.inr ⟨a, ha⟩), ?_⟩
        refine congrArg Sum.inr (Subtype.ext ?_)
        show s(i, a) = s(a, b)
        rw [hb]
        exact Sym2.eq_swap
      · refine ⟨Sum.inr (Sum.inl (Sum.inr
          ⟨s(⟨a, ha⟩, ⟨b, hb⟩), fun h => hab (congrArg Subtype.val (Sym2.mk_isDiag_iff.mp h))⟩)), ?_⟩
        refine congrArg Sum.inr (Subtype.ext ?_)
        rfl

public theorem profileColumnSurjective : Parisi.profileColumnSurjectiveStatement := by
  unfold Parisi.profileColumnSurjectiveStatement
  intro V i x
  rcases x with v | ⟨e, he⟩
  · by_cases h : v = i
    · exact ⟨Sum.inl (), by subst h; rfl⟩
    · exact ⟨Sum.inr (Sum.inl (Sum.inl ⟨v, h⟩)), rfl⟩
  · exact surj_edge V i e he

end Parisi.Profile.Proofs
