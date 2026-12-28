module
public import Parisi.FiniteRecursion.Statements.Tail

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Set
open Parisi Parisi.FiniteRecursion Parisi.Cascade

private lemma integral_gap_sum (ν : OrderLaw) {r : ℕ} (q : Fin (r+1) → UnitQ) :
    ∫ x, (∑ i : Fin r, (Iic (q i.castSucc)).indicator
      (fun _ => (q i.succ).val - (q i.castSucc).val) x) ∂ν.toMeasure =
      ∑ i : Fin r, ν.toMeasure.real (Iic (q i.castSucc)) *
        ((q i.succ).val - (q i.castSucc).val) := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul]
  · intro i _
    exact (integrable_const _).indicator measurableSet_Iic

private lemma integrable_coord (ν : OrderLaw) :
    Integrable (fun x : UnitQ => x.val) ν.toMeasure := by
  refine Integrable.of_bound (C := 1) ?_ ?_
  · exact (continuous_subtype_val).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    have h0 : (0 : ℝ) ≤ x.val := x.property.1
    have h1 : x.val ≤ 1 := x.property.2
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1

private lemma first_moment_of_gap (hG : GapIndicatorStatement) (ν : OrderLaw) {r : ℕ}
    (q : Fin (r+1) → UnitQ) (hq : AtomicGrid ν q) :
    (∑ i, levels ν q i * ((q i.succ).val - (q i.castSucc).val)) =
      (q (Fin.last r)).val - moment ν 1 := by
  obtain ⟨hmono, -, hae⟩ := hq
  have hpt : ∀ᵐ x ∂ν.toMeasure,
      (∑ i : Fin r, (Iic (q i.castSucc)).indicator
        (fun _ => (q i.succ).val - (q i.castSucc).val) x) =
        (q (Fin.last r)).val - x.val := by
    filter_upwards [hae] with x hx
    obtain ⟨j, rfl⟩ := hx
    exact hG r q hmono j
  have h1 := integral_congr_ae hpt
  rw [integral_gap_sum, integral_sub (integrable_const _) (integrable_coord ν),
    integral_const] at h1
  have hu : ν.toMeasure.real univ = 1 := by simp
  have h2 : moment ν 1 = ∫ x, x.val ∂ν.toMeasure := by
    unfold moment
    simp only [pow_one]
  rw [hu, one_smul] at h1
  rw [h2]
  exact h1

public theorem FirstMoment : Parisi.FiniteRecursion.FirstMomentStatement := by
  unfold Parisi.FiniteRecursion.FirstMomentStatement
  intro hG ν r q hq
  exact first_moment_of_gap hG ν q hq

end Parisi.FiniteRecursion.Proofs
