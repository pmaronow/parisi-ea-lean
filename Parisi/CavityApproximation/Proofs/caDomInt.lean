module
public import Parisi.CavityApproximation.Statements.Continuity

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private lemma sum_abs_le_envelope {n : ℕ} (z : Fin n → ℝ) :
    ∑ j, |z j| ≤ Parisi.Local.envelope (I := Fin n) 1 z := by
  unfold Parisi.Local.envelope
  have h1 : ∑ j, |z j| ≤ Real.exp (∑ j, |z j|) := by
    have := Real.add_one_le_exp (∑ j, |z j|)
    linarith
  have h2 : Real.exp (∑ j, |z j|) ≤ Real.exp (1 * (1 + ∑ j, |z j|)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sum_abs_integrable {n : ℕ}
    (hE : Integrable (Parisi.Local.envelope (I := Fin n) 1) (Parisi.iid (Fin n)).toMeasure) :
    Integrable (fun z : Fin n → ℝ => ∑ j, |z j|) (Parisi.iid (Fin n)).toMeasure := by
  refine Integrable.mono' hE ?_ ?_
  · exact (by fun_prop : Measurable fun z : Fin n → ℝ => ∑ j, |z j|).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    show ‖∑ j, |z j|‖ ≤ Parisi.Local.envelope (I := Fin n) 1 z
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg (z j))]
    exact sum_abs_le_envelope z

private lemma affine_sum_abs_integrable {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (c s : ℝ) (hS : Integrable (fun z : Fin n → ℝ => ∑ j, |z j|) μ) :
    Integrable (fun z : Fin n → ℝ => c + s * ∑ j, |z j|) μ :=
  (integrable_const c).add (hS.const_mul s)

private lemma caDom_integrable {n : ℕ}
    (hE : Integrable (Parisi.Local.envelope (I := Fin n) 1) (Parisi.iid (Fin n)).toMeasure)
    (v h : ℝ) :
    Integrable (Parisi.caDom (n := n) v h) (Parisi.iid (Fin n)).toMeasure :=
  affine_sum_abs_integrable _ _ (Real.sqrt v) (sum_abs_integrable hE)

public theorem caDomInt : Parisi.caDomIntStatement := by
  unfold Parisi.caDomIntStatement
  intro hG n v h
  unfold Parisi.Contracts.GaussianStatement at hG
  exact caDom_integrable (hG.2.1 (Fin n) 1) v h

end Parisi.CavityApproximation.Proofs
