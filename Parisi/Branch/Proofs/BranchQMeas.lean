module
public import Parisi.Branch.Statements.Field

namespace Parisi.Branch.Proofs

section Helpers

variable {P X : Type} [MeasurableSpace P] {n : ℕ}

private lemma meas_other (M : P → X → ℝ) (hM : ∀ τ, Measurable fun p => M p τ)
    (u : Fin n → X) (j : Fin n) :
    Measurable fun p => Parisi.Branch.other (M p) u j := by
  by_cases h : j.val = 0
  · simp only [Parisi.Branch.other, h, ↓reduceIte]
    exact measurable_const
  · simp only [Parisi.Branch.other, h, ↓reduceIte]
    exact hM (u j)

private lemma meas_mass (w : P → X → ℝ) (hw : ∀ τ, Measurable fun p => w p τ)
    (u : Fin n → X) :
    Measurable fun p => Parisi.Branch.mass (w p) u :=
  Finset.measurable_prod (f := fun j p => w p (u j)) Finset.univ fun j _ => hw (u j)

private lemma meas_avg [Fintype X] (w M : P → X → ℝ) (hw : ∀ τ, Measurable fun p => w p τ)
    (hM : ∀ τ, Measurable fun p => M p τ) :
    Measurable fun p => Parisi.Branch.avg (w p) (M p) :=
  Finset.measurable_sum (f := fun x p => w p x * M p x) Finset.univ
    fun x _ => (hw x).mul (hM x)

private lemma meas_dens [Fintype X] (w M : P → X → ℝ) (hw : ∀ τ, Measurable fun p => w p τ)
    (hM : ∀ τ, Measurable fun p => M p τ) (u : Fin n → X) :
    Measurable fun q : P × ℝ =>
      Parisi.Branch.dens (M q.1) (Parisi.Branch.avg (w q.1) (M q.1)) q.2 u := by
  have hm : Measurable fun q : P × ℝ => Parisi.Branch.avg (w q.1) (M q.1) :=
    (meas_avg w M hw hM).comp measurable_fst
  have hnum : Measurable fun q : P × ℝ =>
      ∏ j, (1 + q.2 * Parisi.Branch.other (M q.1) u j) :=
    Finset.measurable_prod (f := fun (j : Fin n) (q : P × ℝ) =>
        1 + q.2 * Parisi.Branch.other (M q.1) u j)
      Finset.univ fun j _ =>
        measurable_const.add
          (measurable_snd.mul ((meas_other M hM u j).comp measurable_fst))
  have hden : Measurable fun q : P × ℝ => (1 + q.2 * Parisi.Branch.avg (w q.1) (M q.1)) ^ n :=
    (measurable_const.add (measurable_snd.mul hm)).pow_const n
  exact hnum.div hden

private lemma meas_response [Fintype X] (w M : P → X → ℝ) (E : P → (Fin n → X) → ℂ)
    (hw : ∀ τ, Measurable fun p => w p τ) (hM : ∀ τ, Measurable fun p => M p τ)
    (hE : ∀ u, Measurable fun p => E p u) :
    Measurable fun q : P × ℝ => Parisi.Branch.response (w q.1) (M q.1) (E q.1) q.2 := by
  have hterm : ∀ u : Fin n → X, Measurable fun q : P × ℝ =>
      ((Parisi.Branch.mass (w q.1) u : ℝ) : ℂ) *
        (E q.1 u * ((Parisi.Branch.dens (M q.1) (Parisi.Branch.avg (w q.1) (M q.1)) q.2 u :
          ℝ) : ℂ)) := by
    intro u
    have h1 : Measurable fun q : P × ℝ => ((Parisi.Branch.mass (w q.1) u : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp ((meas_mass w hw u).comp measurable_fst)
    have h2 : Measurable fun q : P × ℝ => E q.1 u := (hE u).comp measurable_fst
    have h3 : Measurable fun q : P × ℝ =>
        ((Parisi.Branch.dens (M q.1) (Parisi.Branch.avg (w q.1) (M q.1)) q.2 u : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (meas_dens w M hw hM u)
    exact h1.mul (h2.mul h3)
  unfold Parisi.Branch.response Parisi.Branch.cavg
  exact Finset.measurable_sum Finset.univ fun u _ => hterm u

end Helpers

public theorem BranchQMeas : Parisi.BranchQMeasStatement := by
  unfold Parisi.BranchQMeasStatement
  intro n x hY hw hE
  have hM : ∀ τ, Measurable fun p : x.A × x.G => Real.exp (-2 * x.Y p.2 τ) := by
    intro τ
    have h1 : Measurable fun p : x.A × x.G => -2 * x.Y p.2 τ :=
      measurable_const.mul ((hY τ).comp measurable_snd)
    exact Real.continuous_exp.measurable.comp h1
  have hEP : ∀ u, Measurable fun p : x.A × x.G => x.E p.2 u :=
    fun u => (hE u).comp measurable_snd
  have hJ : Measurable fun v : (x.A × x.G) × ℝ =>
      Parisi.Branch.response (x.w v.1.1 v.1.2) (x.M v.1.2) (x.E v.1.2) v.2 :=
    meas_response (fun p : x.A × x.G => x.w p.1 p.2) (fun p : x.A × x.G => x.M p.2)
      (fun p : x.A × x.G => x.E p.2) hw hM hEP
  refine ⟨hJ, fun a g => ?_, fun ε => ?_⟩
  · have hs : Measurable fun s : ℝ => ((a, g), s) := measurable_prodMk_left
    have h := hJ.comp hs
    exact h
  · have hA : Measurable fun v : (x.A × x.G) × ℝ => Parisi.Branch.arg ε v.2 := by
      unfold Parisi.Branch.arg
      exact measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))
    have hp : Measurable fun v : (x.A × x.G) × ℝ => (v.1, Parisi.Branch.arg ε v.2) :=
      measurable_fst.prodMk hA
    have h := hJ.comp hp
    exact h

end Parisi.Branch.Proofs
