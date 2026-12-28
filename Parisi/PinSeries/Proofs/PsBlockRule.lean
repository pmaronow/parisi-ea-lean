module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs

open Parisi Parisi.Local

private lemma psStep_zero {I : Type} [DecidableEq I] (z : I → ℝ) (j : I) :
    psStep z j 0 = z := by
  simp [psStep]

private lemma lin_step {I : Type} [Fintype I] [DecidableEq I]
    (u z : I → ℝ) (j : I) (t : ℝ) :
    lin u (psStep z j t) = lin u z + t * u j := by
  unfold lin psStep
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
    ring
  · intro b _ hb
    simp [hb]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma lin_step_hasDeriv {I : Type} [Fintype I] [DecidableEq I]
    (u z : I → ℝ) (j : I) :
    HasDerivAt (fun t : ℝ => lin u (psStep z j t)) (u j) 0 := by
  have e : (fun t : ℝ => lin u (psStep z j t)) = fun t : ℝ => lin u z + t * u j :=
    funext (lin_step u z j)
  rw [e]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (u j)).const_add (lin u z)

public theorem PsBlockRule : Parisi.PsBlockRuleStatement := by
  intro hLog hLine hPos hSmooth I S _ _ _ P hP
  have hvalid : psBase P.w ∧ psBase P.v := hP
  have hw : psBase P.w := hvalid.1
  have hv : psBase P.v := hvalid.2

  have hFirst : ∀ z j, HasDerivAt (fun t : ℝ => P.f (psStep z j t))
      (P.f z * P.g z j) 0 := by
    intro z j
    have hDw := hLog I S P.A P.w hw z j
    have hDv := hLog I S P.A P.v hv z j
    have hL : HasDerivAt (fun t : ℝ => lin P.u (psStep z j t)
        + P.a * Real.log (psZ P.A P.w (psStep z j t))
        + P.b * Real.log (psZ P.A P.v (psStep z j t)))
        (P.u j + P.a * psMean P.A P.w z j + P.b * psMean P.A P.v z j) 0 :=
      ((lin_step_hasDeriv P.u z j).add (hDw.1.const_mul P.a)).add (hDv.1.const_mul P.b)
    have hE := hL.exp
    simp only [psStep_zero] at hE
    exact hE

  have hSecond : ∀ z j, HasDerivAt (fun t : ℝ => P.g (psStep z j t) j) (P.h z j) 0 := by
    intro z j
    have hDw := hLog I S P.A P.w hw z j
    have hDv := hLog I S P.A P.v hv z j
    have h1 := ((hasDerivAt_const (0:ℝ) (P.u j)).add (hDw.2.const_mul P.a)).add
      (hDv.2.const_mul P.b)
    exact h1.congr_deriv (by unfold PsBlock.h; ring)

  have hProd : ∀ z j, HasDerivAt (fun t : ℝ => P.f (psStep z j t) * P.g (psStep z j t) j)
      (P.f z * (P.g z j ^ 2 + P.h z j)) 0 := by
    intro z j
    have h1 := (hFirst z j).mul (hSecond z j)
    refine h1.congr_deriv ?_
    simp only [psStep_zero]
    ring
  have hC := hSmooth hPos I S P hP
  intro z j
  exact hLine I P.f (fun z j => P.f z * P.g z j)
    (fun z j => P.f z * (P.g z j ^ 2 + P.h z j)) hC hFirst hProd z j

end Parisi.PinSeries.Proofs
