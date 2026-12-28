module
public import Parisi.Regression.Statements.Moments

namespace Parisi.Regression.Proofs

open Parisi Parisi.Local MeasureTheory

private theorem abs_le_regTails_aux (u : ℝ) : |u| ≤ Parisi.regTails u := by
  unfold Parisi.regTails
  have h1 : 4 * u + 1 ≤ Real.exp (4 * u) := Real.add_one_le_exp (4 * u)
  have h2 : -4 * u + 1 ≤ Real.exp (-4 * u) := Real.add_one_le_exp (-4 * u)
  have h3 : 0 < Real.exp (4 * u) := Real.exp_pos _
  have h4 : 0 < Real.exp (-4 * u) := Real.exp_pos _
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith
  · rw [abs_of_nonpos hu]
    linarith

private theorem regCost_eq_aux (p : Parameters) (C : Radius) (q : ℝ) (hq : |q| = 4) :
    Parisi.regCost p C q = Real.exp (18 * Parisi.regT p C) := by
  unfold Parisi.regCost
  rw [hq]
  congr 1
  ring

private theorem regTails_bound_aux (p : Parameters) (C : Radius) (s : Parisi.RegSite C)
    (hexp : ∀ q a, Parisi.regExpFacts p s q a) (a : ℕ) :
    Integrable (fun x => Parisi.regTails (Parisi.regM p s a x)) (Parisi.regLaw p s) ∧
      (∫ x, Parisi.regTails (Parisi.regM p s a x) ∂Parisi.regLaw p s)
        ≤ Parisi.regTailBound p C := by
  obtain ⟨i4, b4⟩ := hexp 4 a
  obtain ⟨im4, bm4⟩ := hexp (-4) a
  have c4 : Parisi.regCost p C 4 = Real.exp (18 * Parisi.regT p C) :=
    regCost_eq_aux p C 4 (by norm_num)
  have cm4 : Parisi.regCost p C (-4) = Real.exp (18 * Parisi.regT p C) :=
    regCost_eq_aux p C (-4) (by norm_num)
  rw [c4] at b4
  rw [cm4] at bm4
  have hfun : (fun x => Parisi.regTails (Parisi.regM p s a x)) =
      fun x => Real.exp (4 * Parisi.regM p s a x) + Real.exp (-4 * Parisi.regM p s a x) := by
    funext x
    rfl
  rw [hfun]
  refine ⟨i4.add im4, ?_⟩
  rw [integral_add i4 im4]
  unfold Parisi.regTailBound
  linarith

public theorem RegTails : Parisi.RegTailsStatement := by
  intro p C s hfl hexp
  have key : ∀ a, Integrable (fun x => Parisi.regTails (Parisi.regM p s a x)) (Parisi.regLaw p s) ∧
      (∫ x, Parisi.regTails (Parisi.regM p s a x) ∂Parisi.regLaw p s)
        ≤ Parisi.regTailBound p C :=
    fun a => regTails_bound_aux p C s hexp a
  obtain ⟨hint, hc, -, -⟩ := hfl 0
  have hnorm : |∫ x, Parisi.regM p s 0 x ∂Parisi.regLaw p s|
      ≤ ∫ x, |Parisi.regM p s 0 x| ∂Parisi.regLaw p s := by
    have h := norm_integral_le_integral_norm (μ := Parisi.regLaw p s) (Parisi.regM p s 0)
    simpa only [Real.norm_eq_abs] using h
  have hmono : ∫ x, |Parisi.regM p s 0 x| ∂Parisi.regLaw p s
      ≤ ∫ x, Parisi.regTails (Parisi.regM p s 0 x) ∂Parisi.regLaw p s :=
    integral_mono hint.abs (key 0).1 (fun x => abs_le_regTails_aux (Parisi.regM p s 0 x))
  have hcenter : |Parisi.regCenter p s| ≤ Parisi.regTailBound p C := by
    rw [← hc]
    linarith [(key 0).2]
  unfold Parisi.regMoments
  exact ⟨hcenter, key⟩

end Parisi.Regression.Proofs
