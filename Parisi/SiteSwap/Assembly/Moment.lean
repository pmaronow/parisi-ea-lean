module
public import Parisi.SiteSwap.Statements.Moment
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Parisi
open Spatial

theorem siteSwapTranslate_of_shift (hs : siteSwapShiftRowStatement)
    (hp : siteSwapPairSlotsStatement) : siteSwapTranslateStatement := by
  intro hg p d L ha x s
  have ht := ((hg d).2.2 L).2.2.2.2.1
  have hW := (hp d L 0 s 2 0 1 (by decide) (by decide)).1
  have h := ha.2.2.2.2.2.2.2 .original ∅ 2 _ hW (Equiv.addRight x)
    (fun u v => ht u v x)
  simpa only [Finset.image_empty, hs d L ht x s] using h

theorem siteSwapJensen_of_representation (hm : siteSwapRepresentationStatement)
    (hp : siteSwapPairSlotsStatement) : siteSwapJensenStatement := by
  intro hr p d L ha s
  obtain ⟨ν, hν⟩ := hm hr p d L ha (torusK d L)
  let W := siteSwapAbsRow 0 s 0 1
  have hW : First 2 W := (hp d L 0 s 2 0 1 (by decide) (by decide)).1
  obtain ⟨hi, he⟩ := hν 2 W hW
  obtain ⟨hi8, he8⟩ := hν 2 (fun σ => W σ ^ 8)
    (fun σ τ h => congrArg (fun z : ℝ => z ^ 8) (hW σ τ h))
  change expect p .original ∅ W ^ 8 ≤ expect p .original ∅ (fun σ => W σ ^ 8)
  unfold expect
  rw [← he, ← he8]
  exact (convexOn_pow (𝕜 := ℝ) 8).map_integral_le (continuous_id.pow 8).continuousOn
    isClosed_Ici (Eventually.of_forall fun _ => abs_nonneg _) hi hi8

theorem siteSwapDecay_of_translate_jensen (ht : siteSwapTranslateStatement)
    (hj : siteSwapJensenStatement) (hrange : siteSwapRangeStatement)
    (hroot : siteSwapRootStatement) : siteSwapDecayStatement := by
  intro hm ha hg hr p
  obtain ⟨C, _, hc⟩ := hm p
  obtain ⟨D, hD, hd⟩ := hroot C
  refine ⟨D, hD, ?_⟩
  filter_upwards [hc, hrange] with d h h4
  intro L x s hne hrad
  have h8 := (h L 4 h4 .original).1 s hne
  rw [hrad] at h8
  rw [ht hg p d L (ha p d L) x s]
  exact hd d _ ((hj hr p d L (ha p d L) s).trans h8)

theorem siteSwapDisplacement_of_geometry : siteSwapDisplacementStatement := by
  intro hg d L x y hxy
  have ht := ((hg d).2.2 L).2.2.2.2.1
  have hsum : x + (y - x) = y := by rw [add_comm, sub_add_cancel]
  have hrad : radius (y - x) = 1 := by
    unfold radius
    rw [← ht 0 (y - x) x, zero_add, sub_add_cancel, hxy]
  refine ⟨y - x, ?_, hrad, hsum⟩
  intro hz
  have h0 := (((hg d).2.2 L).1.1 0 (y-x)).2 hz.symm
  exact Nat.zero_ne_one (h0.symm.trans hrad)

end Parisi
