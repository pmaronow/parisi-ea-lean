module
public import Parisi.PinRemoval.Statements.Marks
import Mathlib.Tactic.Ring

public section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial Local PinRemoval

theorem pinRemovalProjection_of_flat (hf : pinRemovalFlattenStatement)
    (hr : pinRemovalRestrictStatement) : pinRemovalProjectionStatement := by
  intro d L S
  obtain ⟨hm, he⟩ := hf d L
  obtain ⟨hg, h⟩ := hr (Node d) (Torus d L) (nodes S)
  refine ⟨hg.comp hm, ?_⟩
  rw [← he, Measure.map_map hg hm] at h
  exact h

theorem pinRemovalGram_of_pairing (hv : pinRemovalVisitStatement)
    (hp : pinRemovalPairingStatement) (hb : pinRemovalBudgetStatement) :
    pinRemovalGramStatement := by
  intro d L S hd hk B u v
  rw [hp d L S (hv d S) hd B u v]
  exact hb d L S hd hk B u v

theorem pinRemovalMeans_of_energy (hv : pinRemovalVisitStatement)
    (he : pinRemovalEnergyStatement) (hp : pinRemovalProjectionStatement)
    (ha : pinRemovalEndpointsStatement) (hm : pinRemovalMassStatement)
    (hs : pinRemovalSmoothStatement) (ht : pinRemovalTestStatement) :
    pinRemovalMeansStatement := by
  intro d L S q n f B hq hF
  obtain ⟨M, hf⟩ := hF
  let D : Pair d L S → Col d L S → ℝ := coeffs S
  let H := response q D f
  have hpos := hm _ _ q D hq
  have hsm := hs _ _ q D (fun x => (hpos x).1) n f
  have hbound : ∀ x, |H x| ≤ M := fun x => ht _ _ n f M (hpos x).2 hf
  have h01 (A : Finset (Torus d L)) (i : Col d L S) :
      variances S A i = 0 ∨ variances S A i = 1 := by
    unfold variances
    split <;> simp
  obtain ⟨hπ, hmap⟩ := hp d L S
  obtain ⟨h0, h1⟩ := ha _ _ _ _ (variances S B) (variances S ∅) H
    hπ hmap hsm.continuous.measurable ⟨M, hbound⟩ (h01 B) (h01 ∅)
  have hchange (A : Finset (Torus d L)) :
      (∫ m, H (masked S A m) ∂(marks d L).toMeasure) = pairMean S A q f := by
    apply integral_congr_ae
    filter_upwards with m
    have e : rawMass q D (masked S A m) = tilted S A q m := by
      funext u
      exact congrArg (fun a => q u * Real.exp a) (he d L S (hv d S) A m u)
    exact congrArg (fun r => testSum (normed r) f) e
  exact ⟨h0.trans (hchange B), h1.trans (hchange ∅)⟩

theorem pinRemovalMarks_of_finite (hfin : pinRemovalFiniteStatement)
    (hgram : pinRemovalGramStatement) (hmeans : pinRemovalMeansStatement) :
    pinRemovalMarksStatement := by
  intro heat d L S q n f B M hd hk hq hn hM hf
  have hnneg (A : Finset (Torus d L)) (i : Col d L S) : 0 ≤ variances S A i := by
    unfold variances
    split <;> simp
  have hK : 0 ≤ (B.card : ℝ) * kappa d := mul_nonneg (Nat.cast_nonneg _)
    (Real.exp_pos _).le
  have h := hfin heat _ _ q (coeffs S) (variances S B) (variances S ∅)
    _ n f M hq (hnneg B) (hnneg ∅) hK (hgram d L S hd hk B) hn hM hf
  obtain ⟨h0, h1⟩ := hmeans d L S q n f B hq ⟨M, hf⟩
  rw [h0, h1] at h
  exact h.trans_eq (by ring)

end Parisi
