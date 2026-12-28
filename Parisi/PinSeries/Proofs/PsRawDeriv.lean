module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs

open Parisi Parisi.Local

private lemma lin_psStep {I : Type} [Fintype I] [DecidableEq I]
    (a z : I → ℝ) (j : I) (t : ℝ) :
    lin a (psStep z j t) = lin a z + t * a j := by
  unfold psStep lin
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have key : ∀ i : I, a i * (z i + t * (if i = j then (1:ℝ) else 0))
      = a i * z i + t * (if i = j then a j else 0) := by
    intro i
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h]
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

private lemma term_deriv {I S : Type} [Fintype I] [DecidableEq I]
    (A : S → I → ℝ) (w : S → ℝ) (z : I → ℝ) (j : I) (l : ℕ) (h : S) :
    HasDerivAt (fun t => w h * Real.exp (lin (A h) (psStep z j t)) * A h j ^ l)
      (w h * Real.exp (lin (A h) z) * A h j ^ (l+1)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => lin (A h) z + t * A h j) (A h j) 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).mul_const (A h j)).const_add (lin (A h) z)
    simpa using this
  have he2 := ((hl.exp).const_mul (w h)).mul_const (A h j ^ l)
  convert he2 using 1
  · funext t
    rw [lin_psStep]
  · simp only [zero_mul, add_zero]
    rw [pow_succ]
    ring

public theorem PsRawDeriv : Parisi.PsRawDerivStatement := by
  intro I S _ _ _ A w z j l
  unfold psRaw
  exact HasDerivAt.fun_sum (fun h _ => term_deriv A w z j l h)

end Parisi.PinSeries.Proofs
