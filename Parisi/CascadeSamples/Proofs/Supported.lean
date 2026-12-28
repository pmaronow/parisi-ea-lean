module
public import Parisi.CascadeSamples.Statements.Array

namespace Parisi.CascadeSamples.Proofs

open MeasureTheory

private theorem continuous_entry_val (i j : ℕ) :
    Continuous (fun R : Parisi.Arr => (R i j).val) :=
  continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))

private theorem isClosed_symm_set :IsClosed {R : Parisi.Arr | ∀ i j, R i j = R j i} := by
  have h : {R : Parisi.Arr | ∀ i j, R i j = R j i} =
      ⋂ i, ⋂ j, {R : Parisi.Arr | R i j = R j i} := by
    ext R
    simp
  rw [h]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  exact isClosed_eq ((continuous_apply j).comp (continuous_apply i))
    ((continuous_apply i).comp (continuous_apply j))

private theorem isClosed_quadratic_set (n : ℕ) (a : Fin n → ℝ) :
    IsClosed {R : Parisi.Arr | 0 ≤ ∑ i, ∑ j, a i * a j * (R i.val j.val).val} := by
  refine isClosed_le continuous_const ?_
  exact continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_entry_val i.val j.val)

private theorem isClosed_gram_set :IsClosed {R : Parisi.Arr | Parisi.Gram R} := by
  have h : {R : Parisi.Arr | Parisi.Gram R} =
      {R : Parisi.Arr | ∀ i j, R i j = R j i} ∩
        ⋂ n, ⋂ a : Fin n → ℝ, {R : Parisi.Arr | 0 ≤ ∑ i, ∑ j, a i * a j * (R i.val j.val).val} := by
    ext R
    simp [Parisi.Gram]
  rw [h]
  exact isClosed_symm_set.inter
    (isClosed_iInter fun n => isClosed_iInter fun a => isClosed_quadratic_set n a)

private theorem isClosed_diag_set :IsClosed {R : Parisi.Arr | ∀ i, (R i i).val = 1} := by
  have h : {R : Parisi.Arr | ∀ i, (R i i).val = 1} =
      ⋂ i, {R : Parisi.Arr | (R i i).val = 1} := by
    ext R
    simp
  rw [h]
  exact isClosed_iInter fun i =>
    isClosed_eq (continuous_entry_val i i) continuous_const

private theorem isClosed_good_set :
    IsClosed {R : Parisi.Arr | Parisi.Gram R ∧ ∀ i, (R i i).val = 1} :=
  isClosed_gram_set.inter isClosed_diag_set

public theorem Supported : Parisi.CascadeSamples.SupportedStatement := by
  intro r b q hm hall
  have hS : MeasurableSet {R : Parisi.Arr | Parisi.Gram R ∧ ∀ i, (R i i).val = 1} :=
    isClosed_good_set.measurableSet
  unfold Parisi.CascadeSamples.drawLaw
  rw [ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff hm.aemeasurable hS).mpr (ae_of_all _ hall)

end Parisi.CascadeSamples.Proofs
