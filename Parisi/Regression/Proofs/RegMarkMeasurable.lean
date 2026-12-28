module
public import Parisi.Regression.Statements.Branch

namespace Parisi.Regression.Proofs

open MeasureTheory
open Parisi Local Contracts

variable {C : Radius} {n : ℕ}

private lemma measurable_sign_coord {V : Type} (j : V) (a : ℕ) :
    Measurable (fun y : (V → ℝ) × RegSample V => sign (y.2 a j)) :=
  (measurable_of_finite (sign : Bool → ℝ)).comp
    ((measurable_pi_apply j).comp ((measurable_pi_apply a).comp measurable_snd))

private lemma measurable_regY_pair {V : Type} [Fintype V] (a : ℕ) :
    Measurable (fun y : (V → ℝ) × RegSample V => regY y.1 (y.2 a)) := by
  unfold regY
  exact Finset.measurable_sum Finset.univ fun j _ =>
    (((measurable_pi_apply j).comp measurable_fst).mul (measurable_sign_coord j a))

private lemma measurable_regProduct_pair {V : Type} [Fintype V] (ω : ℝ) (a : ℕ) :
    Measurable (fun y : (V → ℝ) × RegSample V => regProduct ω a y.1 y.2) := by
  have h0 : Measurable (fun y : (V → ℝ) × RegSample V => regY y.1 (y.2 0)) :=
    measurable_regY_pair 0
  have ha : Measurable (fun y : (V → ℝ) × RegSample V => regY y.1 (y.2 a)) :=
    measurable_regY_pair a
  have e1 : Measurable (fun y : (V → ℝ) × RegSample V =>
      ((ω * regY y.1 (y.2 0) : ℝ) : ℂ) * Complex.I) :=
    (Complex.measurable_ofReal.comp (h0.const_mul ω)).mul_const _
  have e2 : Measurable (fun y : (V → ℝ) × RegSample V =>
      (Real.exp (-2 * regY y.1 (y.2 a)) : ℂ)) :=
    Complex.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (ha.const_mul (-2)))
  unfold regProduct phase
  exact (Complex.continuous_exp.measurable.comp e1).mul e2

private lemma measurable_regWord_pair {V : Type} [Fintype V] (ω : ℝ) (m : ℕ) :
    Measurable (fun y : (V → ℝ) × RegSample V => regWord m (fun a => regProduct ω a y.1 y.2)) := by
  unfold regWord
  exact (Finset.measurable_sum (Finset.Ico 1 m) fun j _ => measurable_regProduct_pair ω j).sub
    ((measurable_regProduct_pair ω m).const_mul _)

private lemma measurable_regBranchMark (p : Parameters) (s : RegSite C) (F : Test n)
    (ω : ℝ) (l : Bool) (hc : Measurable (regCenterTest p s F)) :
    Measurable (regBranchMark p s F ω l) := by
  have hcen : Measurable (fun y : RegMark s.U => regCenterTest p s F y.2) :=
    hc.comp measurable_snd
  unfold regBranchMark
  cases l
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    exact hcen
  · simp only [↓reduceIte]
    exact hcen.mul (measurable_regWord_pair ω n)

public theorem RegMarkMeasurable : Parisi.RegMarkMeasurableStatement := by
  unfold Parisi.RegMarkMeasurableStatement
  intro p C s n F ω l hc
  exact (measurable_regBranchMark p s F ω l hc).stronglyMeasurable

end Parisi.Regression.Proofs
