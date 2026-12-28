module
public import Parisi.Retention.Statements.Selection
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Filter Set Topology
namespace Parisi
open Local Contracts

theorem retentionCostNonneg : retentionCostNonnegStatement := by
  intro X α s
  unfold retentionCost thin defect mean rowSq
  exact add_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _))
    (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

theorem retentionCostLimit_of_add (ha : retentionCostAddStatement) :
    retentionCostLimitStatement := by
  intro rid p C D reg α hα
  obtain ⟨_, _, stats⟩ := rid p
  have hδ := reg.2.2.1
  have hb := reg.2.2.2
  have lim := (hb.div_const α).add (hδ.add (hb.const_mul ((1 - α) / α)))
  rw [zero_div, mul_zero, add_zero, add_zero] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  have h := (stats _ (D n).K (D n).valid).2.1 α hα
  dsimp only
  rw [ha, h.2.2.1, h.2.2.2.1]

theorem retentionWitness_of_order (ho : retentionTestOrderStatement) :
    retentionWitnessStatement := by
  intro V _ _ _ α hα hmass f g M ε τ hM hε hτ hf hg hlarge hsmall
  by_contra hno
  have h := ho V α hα hmass f g τ M (τ * ε) (by
    intro s hs
    by_cases he : ε ≤ f s
    · have hlt : τ < g s := lt_of_not_ge fun hle => hno ⟨s, hs, he, hle⟩
      calc
        τ * f s ≤ τ * M := mul_le_mul_of_nonneg_left (hf s hs) hτ.le
        _ = M * τ := mul_comm _ _
        _ ≤ M * g s := mul_le_mul_of_nonneg_left hlt.le hM.le
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hτ.le hε.le)
    · exact (mul_le_mul_of_nonneg_left (le_of_not_ge he) hτ.le).trans
        (le_add_of_nonneg_right (mul_nonneg hM.le (hg s))))
  linarith only [h, hsmall, mul_le_mul_of_nonneg_left hlarge hτ.le]

theorem retentionSelection_of_witness (hw : retentionWitnessStatement)
    (hc : retentionCostLimitStatement) (hn : retentionCostNonnegStatement)
    (hr : retentionRestrictionStatement) (hb : retentionFixedBoundStatement) :
    retentionSelectionStatement := by
  intro rid p C D reg α hα ε hε hbad τ hτ
  obtain ⟨M, hM, bound⟩ := hb rid p C α hα.1
  obtain ⟨_, _, stats⟩ := rid p
  have lim := (hc rid p C D reg α hα).const_mul M
  rw [mul_zero] at lim
  obtain ⟨n, hlarge, hsmall⟩ :=
    (hbad.and_eventually (lim.eventually_lt_const (mul_pos hτ hε))).exists
  have mass := ((stats _ (D n).K (D n).valid).2.1 α hα).1
  obtain ⟨s, hs, hgap, hcost⟩ := hw (D n).V α hα mass
    (fun s => max (optimum p - increment p (retained (D n).K α s)) 0)
    (retentionCost (D n) α) M ε τ hM hε hτ (bound (D n) (reg.1 n)) (hn _ _) hlarge hsmall
  have valid := hr (D n) α hα.1 s
  let X : System := ⟨↥s, inferInstance, inferInstance, Finset.nonempty_coe_sort.mpr hs,
    retained (D n).K α s, valid.1⟩
  refine ⟨X, fun i => (valid.2 i).trans
    (div_le_div_of_nonneg_right (reg.1 n i.val) hα.1.le), hcost, ?_⟩
  exact le_sub_comm.mp ((le_max_iff.mp hgap).resolve_right (not_le.mpr hε))

theorem retentionPointwise_of_exclusion (hs : retentionSelectionStatement)
    (he : retentionExclusionStatement) (hb : retentionMeanEnvelopeStatement) :
    retentionPointwiseStatement := by
  intro rid lower p C D reg α hα
  obtain ⟨_, h⟩ := hb rid p C
  refine tendsto_order.mpr ⟨fun b hneg => Eventually.of_forall fun n =>
    hneg.trans_le (h (D n) (reg.1 n) α hα).1, ?_⟩
  intro b hpos
  let R : Radius := ⟨C.val / α, (one_le_div hα.1).mpr (hα.2.le.trans C.property)⟩
  have hn : ¬ ∃ᶠ n in atTop, 2 * (b / 2) ≤ retentionMeanDeficit p (D n).K α :=
    fun hbad => he lower p R _ (half_pos hpos)
      (hs rid p C D reg α hα _ (half_pos hpos) hbad)
  simpa only [mul_div_cancel₀ b (two_ne_zero' ℝ), not_le] using not_frequently.mp hn

end Parisi
