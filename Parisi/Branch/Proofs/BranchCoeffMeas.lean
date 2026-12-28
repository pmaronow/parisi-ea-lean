module
public import Parisi.Branch.Statements.Moment

namespace Parisi.Branch.Proofs

open Parisi.Branch

section Helpers

variable {P : Type} [MeasurableSpace P]

private lemma meas_mass {X : Type} {n : ℕ} (W : P → X → ℝ)
    (hW : ∀ τ, Measurable fun p => W p τ) (u : Fin n → X) :
    Measurable fun p => mass (W p) u := by
  unfold mass
  exact Finset.measurable_prod _ fun j _ => hW (u j)

private lemma meas_avg {X : Type} [Fintype X] (W : P → X → ℝ)
    (hW : ∀ τ, Measurable fun p => W p τ) (M : P → X → ℝ)
    (hM : ∀ τ, Measurable fun p => M p τ) :
    Measurable fun p => avg (W p) (M p) := by
  unfold avg
  exact Finset.measurable_sum _ fun τ _ => (hW τ).mul (hM τ)

private lemma meas_other {X : Type} {n : ℕ} (M : P → X → ℝ)
    (hM : ∀ τ, Measurable fun p => M p τ) (u : Fin n → X) (j : Fin n) :
    Measurable fun p => other (M p) u j := by
  unfold other
  split_ifs
  · exact measurable_const
  · exact hM _

private lemma meas_slope {X : Type} [Fintype X] {n : ℕ} (W : P → X → ℝ)
    (hW : ∀ τ, Measurable fun p => W p τ) (M : P → X → ℝ)
    (hM : ∀ τ, Measurable fun p => M p τ) (u : Fin n → X) :
    Measurable fun p => slope (M p) (avg (W p) (M p)) u := by
  unfold slope tail
  exact (Finset.measurable_sum _ fun j _ => meas_other M hM u j).sub
    (measurable_const.mul (meas_avg W hW M hM))

private lemma meas_ite {X : Type} [Fintype X] {n : ℕ} (W : P → X → ℝ)
    (hW : ∀ τ, Measurable fun p => W p τ) (M : P → X → ℝ)
    (hM : ∀ τ, Measurable fun p => M p τ) (u : Fin n → X) (b : Bool) :
    Measurable fun p =>
      (↑(if b then slope (M p) (avg (W p) (M p)) u else 1) : ℂ) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact measurable_const
  · simp only [ite_true]
    exact Complex.measurable_ofReal.comp (meas_slope W hW M hM u)

private lemma meas_coeff {X : Type} [Fintype X] {n : ℕ} (W : P → X → ℝ)
    (hW : ∀ τ, Measurable fun p => W p τ) (M : P → X → ℝ)
    (hM : ∀ τ, Measurable fun p => M p τ) (E : P → (Fin n → X) → ℂ)
    (hE : ∀ u, Measurable fun p => E p u) (b : Bool) :
    Measurable fun p => coeff (W p) (M p) (E p) b := by
  unfold coeff cavg
  refine Finset.measurable_sum _ fun u _ => ?_
  refine Measurable.mul ?_ ?_
  · exact Complex.measurable_ofReal.comp (meas_mass W hW u)
  · exact Measurable.mul (hE u) (meas_ite W hW M hM u b)

end Helpers

public theorem BranchCoeffMeas : Parisi.BranchCoeffMeasStatement := by
  intro n x hY hw hE b
  refine Measurable.stronglyMeasurable ?_
  have hM : ∀ τ, Measurable fun p : x.A × x.G => x.M p.2 τ := fun τ =>
    Measurable.exp (measurable_const.mul ((hY τ).comp measurable_snd))
  have hE' : ∀ u, Measurable fun p : x.A × x.G => x.E p.2 u := fun u =>
    (hE u).comp measurable_snd
  exact meas_coeff (P := x.A × x.G) (fun p => x.w p.1 p.2) hw (fun p => x.M p.2) hM
    (fun p => x.E p.2) hE' b

end Parisi.Branch.Proofs
