module
public import Parisi.Heat.Statements.Product
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod

namespace Parisi.Heat.Proofs

private lemma line_self {I : Type} (q : I → ℝ) (i : I)
    (r : {j : I // j ≠ i} → ℝ) (y : ℝ) :
    Parisi.Heat.line q i r y i = y := by
  simp [Parisi.Heat.line, Parisi.Heat.joinAt]

private lemma line_ne {I : Type} (q : I → ℝ) (i : I)
    (r : {j : I // j ≠ i} → ℝ) (y : ℝ) (k : I) (hk : k ≠ i) :
    Parisi.Heat.line q i r y k = Real.sqrt (q k) * r ⟨k, hk⟩ := by
  simp [Parisi.Heat.line, Parisi.Heat.joinAt, hk]

public theorem Line : Parisi.Heat.LineStatement := by
  unfold Parisi.Heat.LineStatement
  intro I _ _ q i r
  refine ⟨?_, ?_⟩
  · rw [contDiff_pi]
    intro k
    by_cases hk : k = i
    · rw [show (fun x : ℝ => Parisi.Heat.line q i r x k) = fun x => x from
        funext fun x => by rw [hk]; exact line_self q i r x]
      exact contDiff_id
    · rw [show (fun x : ℝ => Parisi.Heat.line q i r x k) =
          fun _ => Real.sqrt (q k) * r ⟨k, hk⟩ from
        funext fun x => line_ne q i r x k hk]
      exact contDiff_const
  · intro y
    rw [hasDerivAt_pi]
    intro k
    by_cases hk : k = i
    · rw [show (fun x : ℝ => Parisi.Heat.line q i r x k) = fun x => x from
        funext fun x => by rw [hk]; exact line_self q i r x, hk, Pi.single_eq_same]
      exact hasDerivAt_id y
    · rw [show (fun x : ℝ => Parisi.Heat.line q i r x k) =
          fun _ => Real.sqrt (q k) * r ⟨k, hk⟩ from
        funext fun x => line_ne q i r x k hk, Pi.single_eq_of_ne hk]
      exact hasDerivAt_const y _

end Parisi.Heat.Proofs
