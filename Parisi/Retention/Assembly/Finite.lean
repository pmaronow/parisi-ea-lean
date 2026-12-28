module
public import Parisi.Retention.Statements.Finite

@[expose] public section
noncomputable section
open Set
namespace Parisi
open Local Contracts

theorem retentionSetBound_of_restriction (hr : retentionRestrictionStatement) :
    retentionSetBoundStatement := by
  intro rid p
  obtain ⟨B, hB, h⟩ := rid p
  refine ⟨B, hB, ?_⟩
  intro X α hα s hs
  let : Nonempty (↥s) := Finset.nonempty_coe_sort.mpr hs
  have hA := (h _ (retained X.K α s) (hr X α hα s).1).1
  rw [abs_sub_comm]
  exact (abs_sub _ _).trans (add_le_add_right hA _)

theorem retentionFixedBound_of_set (hr : retentionRestrictionStatement)
    (hm : retentionMeanLeStatement) (hs : retentionSetBoundStatement) :
    retentionFixedBoundStatement := by
  intro rid p C α hα
  obtain ⟨B, hB, h⟩ := hs rid p
  have hC : 0 < C.val := lt_of_lt_of_le zero_lt_one C.property
  refine ⟨|optimum p| + B * (1 + C.val / α),
    add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos hB (add_pos zero_lt_one (div_pos hC hα))), ?_⟩
  intro X hX s hne
  let : Nonempty (↥s) := Finset.nonempty_coe_sort.mpr hne
  have hav := hm _ (row (retained X.K α s)) (C.val / α)
    (fun i => ((hr X α hα s).2 i).trans (div_le_div_of_nonneg_right (hX i.val) hα.le))
  refine le_trans (max_le (le_abs_self _) (abs_nonneg _)) ?_
  rw [abs_sub_comm]
  exact (h X α hα s hne).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hav _) hB.le) _)

theorem retentionMeanEnvelope_of_set (hm : retentionMeanLeStatement)
    (hs : retentionSetBoundStatement) (ho : retentionAverageOrderStatement) :
    retentionMeanEnvelopeStatement := by
  intro rid p C
  obtain ⟨B, hB, h⟩ := hs rid p
  obtain ⟨_, _, hstats⟩ := rid p
  refine ⟨|optimum p| + B * (1 + C.val), ?_⟩
  intro X hX α hα
  have st := (hstats _ X.K X.valid).2.1 α hα
  have hd := ho X.V α hα st.1 |optimum p| B
    (fun s => max (optimum p - increment p (retained X.K α s)) 0)
    (fun s => |increment p (retained X.K α s) - optimum p|)
    (fun s => mean (row (retained X.K α s))) (by
      intro s hne
      refine ⟨le_max_right _ _, ?_, h X α hα.1 s hne⟩
      rw [abs_sub_comm]
      exact max_le (le_abs_self _) (abs_nonneg _))
  refine ⟨hd.1, hd.2.1, hd.2.2.trans ?_⟩
  rw [st.2.1]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add_right (hm _ _ _ hX) _) hB.le) _

end Parisi
