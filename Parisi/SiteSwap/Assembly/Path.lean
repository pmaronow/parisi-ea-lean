module
public import Parisi.SiteSwap.Statements.Path
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Spatial

theorem siteSwapPathScore_of_integral_sampling (hi : siteSwapScoreIntegralStatement)
    (hm : siteSwapRepresentationStatement) (hr : siteSwapRowRelabelStatement)
    (hp : siteSwapPairSlotsStatement) (hs : siteSwapSignedSlotsStatement) :
    siteSwapPathScoreStatement := by
  intro hrep p d L ha x s F hF hU θ
  let K := swappedProfile x s θ
  obtain ⟨ν, hν⟩ := hm hrep p d L ha K
  have hrow (a b : ℕ) := hν (a+b+1) (siteSwapAbsRow x s a b)
    (hp d L x s _ a b (by omega) (by omega)).1
  have hscore := hν 6 _ (hs d L x s F hF)
  unfold along
  rw [← hscore.2, ← (hrow 0 1).2]
  apply hi d L x s F hU ν.toMeasure hscore.1 (fun a b => (hrow a b).1)
  intro a b hab
  exact (hrow a b).2.trans ((hr hrep p d L K x s a b hab).trans (hrow 0 1).2.symm)

theorem siteSwapDerivative_of_path_score (hi : siteSwapPathScoreStatement)
    (hp : siteSwapPairSlotsStatement) : siteSwapDerivativeStatement := by
  intro hr p C d L ha hc x s hne F hF hU θ hθ
  have hW := (hp d L x s 2 0 1 (by decide) (by decide)).1
  have hpath := (hc .original ∅ x s hne).2 _ hW (fun _ => abs_nonneg _) θ hθ
  rw [abs_mul, abs_of_pos p.ht, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hi hr p d L ha x s F hF hU θ).trans
    (mul_le_mul_of_nonneg_left hpath (by norm_num))) p.ht.le

theorem siteSwapSegment_of_derivative (hd : siteSwapDerivativeStatement) :
    siteSwapSegmentStatement := by
  intro hr p C d L ha hc x s hne F hF hU
  obtain ⟨_, hder, hzero, hone⟩ := (hc .original ∅ x s hne).1 4 F (by decide) hF
  have h1 := hone (Finset.notMem_empty _) (Finset.notMem_empty _)
  rw [abs_sub_comm, ← h1, ← hzero, ← Real.norm_eq_abs]
  apply norm_image_sub_le_of_norm_deriv_le_segment_01' hder
  intro θ hθ
  rw [Real.norm_eq_abs]
  exact hd hr p C d L ha hc x s hne F hF hU θ (Ico_subset_Icc_self hθ)

theorem siteSwapPublic_of_cylinder_mixture (hf : siteSwapCylinderStatement)
    (hm : siteSwapMixtureStatement) : siteSwapPublicStatement := by
  intro he hr p d L n F hF
  obtain ⟨ν, hν⟩ := hm _ _ (finite p d L).toMeasure _ (hr.1 (Spin (Torus d L))).1
  obtain ⟨hmeas, hint⟩ := hf d L n F hF
  obtain ⟨ho, hi, _⟩ := hν F hmeas (hint ν)
  exact ⟨fun G => hint (replicas G), ho, hi, he.2 p d L n F hF⟩

theorem siteSwapExchange_of_segment (hs : siteSwapSegmentStatement)
    (hb : siteSwapPublicStatement) : siteSwapExchangeStatement := by
  intro he ha hr p
  obtain ⟨C, hC, hc⟩ := he.1 p.t p.ht
  refine ⟨p.t * (64 * C), mul_pos p.ht (mul_pos (by norm_num) hC), ?_⟩
  intro d L x s hne F hF hU
  have hswap : First 4 (swapTest x (x+s) F) := by
    intro σ τ h
    exact hF _ _ (fun i hi => congrArg (fun v => v ∘ Equiv.swap x (x+s)) (h i hi))
  rw [← (hb he hr p d L 4 F hF).2.2.2, ← (hb he hr p d L 4 _ hswap).2.2.2]
  exact hs hr p C d L (ha p d L) (hc p rfl d L) x s hne F hF hU

end Parisi
