module
public import Parisi.Heat.Statements.Product

namespace Parisi.Heat.Proofs

open Parisi.Heat Parisi.Local

private lemma joinAt_self {I : Type} [DecidableEq I] (i : I) (y : ℝ) (r : Rest i → ℝ) :
    joinAt i y r i = y := by
  simp [joinAt, Equiv.funSplitAt, Equiv.piSplitAt]

private lemma joinAt_ne {I : Type} [DecidableEq I] (i : I) (y : ℝ) (r : Rest i → ℝ)
    (j : I) (h : j ≠ i) :
    joinAt i y r j = r ⟨j, h⟩ := by
  simp [joinAt, Equiv.funSplitAt, Equiv.piSplitAt, h]

public theorem UpdatePoint : Parisi.Heat.UpdatePointStatement := by
  intro I _ q i u z r
  funext k
  by_cases hk : k = i
  · subst hk
    simp [heatPoint, line, joinAt_self]
  · simp [heatPoint, line, joinAt_ne i _ _ k hk, hk]

end Parisi.Heat.Proofs
