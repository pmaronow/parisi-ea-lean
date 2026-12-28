module
public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

open Parisi

private lemma lcOdd_refl_refl {d : Dim} {L : Side} (r z : Torus d L) :
    LCOddD r (LCOddD r z) = z :=
  sub_sub_cancel r z

private lemma lcOdd_swap_or {d : Dim} {L : Side} (r b x : Torus d L) :
    Equiv.swap b (LCOddD r b) x = x ∨ Equiv.swap b (LCOddD r b) x = LCOddD r x := by
  have hD : LCOddD r (LCOddD r b) = b := lcOdd_refl_refl r b
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · exact Or.inr (congrArg (LCOddD r) h1).symm
  · exact Or.inr (by rw [h2, hD])
  · exact Or.inl rfl

private lemma lcOdd_pair_or {d : Dim} {L : Side} (r b z w : Torus d L)
    (h : w = z ∨ w = LCOddD r z) :
    LCOddB r b w = z ∨ LCOddB r b w = LCOddD r z := by
  rcases h with h | h
  · rw [h]
    exact lcOdd_swap_or r b z
  · rw [h]
    rcases lcOdd_swap_or r b (LCOddD r z) with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (h1.trans (lcOdd_refl_refl r z))

private lemma lcOdd_comp_D_within {d : Dim} {L : Side} (r : Torus d L)
    (P : Torus d L → Torus d L) (h : LCOddWithin r P) :
    LCOddWithin r (LCOddD r ∘ P) := by
  unfold LCOddWithin at h ⊢
  intro z
  rcases h z with h' | h'
  · exact Or.inr (congrArg (LCOddD r) h')
  · exact Or.inl ((congrArg (LCOddD r) h').trans (lcOdd_refl_refl r z))

private lemma lcOdd_comp_B_within {d : Dim} {L : Side} (r b : Torus d L)
    (P : Torus d L → Torus d L) (h : LCOddWithin r P) :
    LCOddWithin r (LCOddB r b ∘ P) := by
  unfold LCOddWithin at h ⊢
  intro z
  exact lcOdd_pair_or r b z (P z) (h z)

public theorem LCOddOrbit : Parisi.LCOddOrbitStatement := by
  unfold Parisi.LCOddOrbitStatement
  intro d L r b P hP
  exact ⟨lcOdd_comp_D_within r P hP, lcOdd_comp_B_within r b P hP⟩

end Parisi.LocalChain.Proofs

public theorem Parisi.LCOddOrbit : Parisi.LCOddOrbitStatement :=
  Parisi.LocalChain.Proofs.LCOddOrbit
