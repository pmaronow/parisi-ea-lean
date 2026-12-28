module
public import Parisi.GrowingComparison.Statements.Root
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section
namespace Parisi
open Spatial

theorem gcLeft_of_neighbors (small : gcFormSmallStatement) (value : gcFormValueStatement)
    (data : gcNeighborDataStatement) (actK : gcNeighborActStatement) : gcLeftStatement := by
  intro geom d L dir
  obtain ⟨ha, hb, hm⟩ := data geom d L dir
  refine ⟨small d L _ _ _ ha hb hm, ?_⟩
  intro σ x
  have h := actK geom d L σ x 0
  rw [add_zero] at h
  unfold gcLeft grad raw diff
  rw [value, h, actK geom d L σ x (unit d L)]
  simp only [one_div, mul_inv_rev]
  ring

theorem gcRight_of_form (small : gcFormSmallStatement) (value : gcFormValueStatement) :
    gcRightStatement := by
  intro d L dir
  unfold gcRight
  constructor
  · apply small
    · simpa only [Finset.mem_singleton, forall_eq, dir.1] using (show 0 ≤ (2 : ℕ) by decide)
    · simpa only [Finset.mem_singleton, forall_eq, dir.2.1] using (show 1 ≤ (2 : ℕ) by decide)
    · norm_num
  · intro σ x
    rw [value, Finset.sum_singleton, Finset.sum_singleton, add_zero]
    unfold phiDiff diff
    ring

theorem gcRoot_of_fields (direction : gcDirectionStatement) (left : gcLeftStatement)
    (right : gcRightStatement) (odd : gcParityStatement) (node : gcNodeInputStatement)
    (split : gcSplitStatement) (cancel : gcCancelStatement) (single : gcSingleStatement)
    (first : gcFieldsStatement) : gcRootStatement := by
  intro geom p d L B A m law facts near reg
  have dir := direction geom d L
  obtain ⟨hl, vl⟩ := left geom d L dir
  obtain ⟨hr, vr⟩ := right d L dir
  refine ⟨node d L B A m near reg dir hl hr (odd d L _ vr), ?_⟩
  intro i
  let F : Test d L := fun σ =>
    (gcLeft d L).value σ 0 * applyChain (gcNode d L).chain (gcNode d L).input.value σ 0
  have eqn (σ : Config d L) : gradLo d L σ 0 * grad d L σ 0 = 4 * F σ := by
    have h := (single d L _ _ vr σ 0).trans (cancel d L dir facts (split d L) σ 0)
    rw [← h, ← vl σ 0]
    unfold F gcNode
    ring
  have hF : First 2 F := by
    intro σ τ h
    apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by norm_num)
    rw [← eqn, ← eqn]
    exact congrArg₂ (· * ·) ((first d L).2.1 σ τ h) ((first d L).1 σ τ h)
  unfold gcJ
  simp_rw [eqn]
  exact law.smul i B 4 F hF

end Parisi
