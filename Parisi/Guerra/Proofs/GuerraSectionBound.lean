module
public import Parisi.Guerra.Statements.Pressure

namespace Parisi.Guerra.Proofs

open MeasureTheory

private lemma edgeAbsSum_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (b : Edge V → ℝ) : 0 ≤ ∑ e : Edge V, |b e| :=
  Finset.sum_nonneg fun e _ => abs_nonneg (b e)

private lemma edgeAbsSum_measurable {V : Type} [Fintype V] [DecidableEq V] :
    Measurable fun b : Edge V → ℝ => ∑ e : Edge V, |b e| :=
  Finset.measurable_sum _ fun e _ =>
    continuous_abs.measurable.comp (measurable_pi_apply e)

private lemma edgeAbsSum_integrable {V : Type} [Fintype V] [DecidableEq V]
    (hEnv : Integrable (Local.envelope (I := Edge V) 1) (iid (Edge V)).toMeasure) :
    Integrable (fun b : Edge V → ℝ => ∑ e : Edge V, |b e|) (iid (Edge V)).toMeasure := by
  refine Integrable.mono' hEnv edgeAbsSum_measurable.aestronglyMeasurable ?_
  refine ae_of_all _ fun b => ?_
  have hS := edgeAbsSum_nonneg b
  have h1 := Real.add_one_le_exp (1 + ∑ e : Edge V, |b e|)
  show ‖∑ e : Edge V, |b e|‖ ≤ Real.exp (1 * (1 + ∑ i : Edge V, |b i|))
  rw [Real.norm_eq_abs, abs_of_nonneg hS, one_mul]
  linarith

public theorem GuerraSectionBound : Parisi.GuerraSectionBoundStatement := by
  intro p V _ _ _ h hEnv
  have hS := edgeAbsSum_integrable hEnv
  have hfun : (fun b : Edge V → ℝ =>
      (Fintype.card V : ℝ) * Real.log 2 + Parisi.guerraBound p (h, b))
      = fun b : Edge V → ℝ =>
        ((Fintype.card V : ℝ) * Real.log 2 + ∑ i, |h i|) +
          Real.sqrt (p.t / Fintype.card V) * ∑ e : Edge V, |b e| := by
    funext b
    dsimp only [Parisi.guerraBound]
    ring
  rw [hfun]
  exact (integrable_const _).add (hS.const_mul _)

end Parisi.Guerra.Proofs
