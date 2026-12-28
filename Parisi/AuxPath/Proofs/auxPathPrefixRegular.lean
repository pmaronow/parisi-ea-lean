module
public import Parisi.AuxPath.Statements.Tower

namespace Parisi.AuxPath.Proofs

open MeasureTheory

variable {d : Parisi.Dim} {L : Parisi.Side}

private theorem measurable_pathAt_prefix (k : ℕ) :
    Measurable (fun w : Parisi.Spatial.Path d L => Parisi.Spatial.pathAt w k) := by
  refine measurable_pi_iff.mpr fun x => ?_
  unfold Parisi.Spatial.pathAt
  refine measurable_const.mul ?_
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases h : i.val < k
  · simp only [h, ite_true]
    exact (measurable_pi_apply x).comp (measurable_pi_apply i)
  · simp only [h, ite_false]
    exact measurable_const

private theorem pathAt_congr_prefix (k : ℕ) (w w' : Parisi.Spatial.Path d L)
    (hw : ∀ i : Fin (Parisi.Spatial.depth d), i.val < k → w i = w' i) :
    Parisi.Spatial.pathAt w k = Parisi.Spatial.pathAt w' k := by
  funext x
  unfold Parisi.Spatial.pathAt
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val < k
  · simp only [h, ite_true]
    rw [hw i h]
  · simp only [h, ite_false]

private theorem sub_depth_le (k : ℕ) : Parisi.Spatial.depth d - k ≤ Parisi.Spatial.depth d :=
  Nat.sub_le _ _

private theorem curv_bound_le (k : ℕ) :
    2 * (((Parisi.Spatial.depth d - k : ℕ) : ℝ) + 1) * (1 : ℝ) ^ 2 ≤
      2 * ((Parisi.Spatial.depth d : ℝ) + 1) := by
  have h : ((Parisi.Spatial.depth d - k : ℕ) : ℝ) ≤ (Parisi.Spatial.depth d : ℝ) :=
    Nat.cast_le.mpr (sub_depth_le k)
  rw [one_pow, mul_one]
  linarith

public theorem auxPathPrefixRegular : Parisi.auxPathPrefixRegularStatement := by
  unfold Parisi.auxPathPrefixRegularStatement
  intro d L hc H B hB
  unfold Parisi.AuxPath.prefixRegular Parisi.AuxPath.prefixOnly
  intro k _
  obtain ⟨hM1, hM2, hbd⟩ := hc B (Parisi.Spatial.depth d - k) (sub_depth_le k)
  have hpair : Measurable (fun w : Parisi.Spatial.Path d L => (H, Parisi.Spatial.pathAt w k)) :=
    measurable_const.prodMk (measurable_pathAt_prefix k)
  have hmean : Measurable (Parisi.AuxPath.prefixMean H B k) :=
    hM1.comp hpair
  have hcurvm : Measurable (Parisi.AuxPath.prefixCurv H B k) :=
    hM2.comp hpair
  have hbound : ∀ w, |Parisi.AuxPath.prefixMean H B k w| ≤ 1 := fun w =>
    (hbd 1 zero_le_one hB H (Parisi.Spatial.pathAt w k)).1
  have hcurv : ∀ w, |Parisi.AuxPath.prefixCurv H B k w| ≤ 2 * ((Parisi.Spatial.depth d : ℝ) + 1) :=
    fun w => (hbd 1 zero_le_one hB H (Parisi.Spatial.pathAt w k)).2.trans (curv_bound_le k)
  have hdep : ∀ w w' : Parisi.Spatial.Path d L,
      (∀ i : Fin (Parisi.Spatial.depth d), i.val < k → w i = w' i) →
      Parisi.AuxPath.prefixMean H B k w = Parisi.AuxPath.prefixMean H B k w' := by
    intro w w' hw
    unfold Parisi.AuxPath.prefixMean
    rw [pathAt_congr_prefix k w w' hw]
  exact ⟨⟨hmean, ⟨1, hbound⟩, hdep⟩, hbound, hcurvm, hcurv⟩

end Parisi.AuxPath.Proofs
