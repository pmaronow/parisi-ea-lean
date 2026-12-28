module
public import Parisi.SwapRemainder.Statements.Score
import Mathlib.Analysis.Calculus.Deriv.Mul

public section
open Set
namespace Parisi
open Spatial

theorem sRScoreIteration_of_within (hsup : SRScoreSupportStatement)
    (hw : SRScoreWithinStatement) : SRScoreIterationStatement := by
  intro p D d L i hscore n x s U hn hs hU
  let F := fun (j : ℕ) (θ : ℝ) => p.t^j * along p i ∅ x s (sRScoreWord n j x s U) θ
  have hF : ∀ j : ℕ, ∀ θ ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (F j) (F (j+1) θ) (Icc 0 1) θ := by
    intro j θ hθ
    have hstep := ((hscore i ∅ x s hs).1 (n+2*j) _ (by omega)
      (hsup d L n j x s U hU)).2.1 θ hθ
    have hword : sRScoreWord n (j+1) x s U =
        fun σ => sRScoreWord n j x s U σ * score (n+2*j) x s σ := by
      funext σ
      simp only [sRScoreWord, Finset.prod_range_succ, mul_assoc]
    dsimp only [F]
    rw [hword, pow_succ, mul_assoc]
    exact hstep.const_mul (p.t^j)
  have hzero : F 0 = along p i ∅ x s U := by
    funext θ
    have hword : sRScoreWord n 0 x s U = U := by
      funext σ
      simp only [sRScoreWord, Finset.range_zero, Finset.prod_empty, mul_one]
    simp only [F, hword, pow_zero, one_mul]
  obtain ⟨hcd, heq⟩ := hw F hF
  rw [hzero] at hcd heq
  exact ⟨hcd, fun j θ hθ => heq j hθ⟩

theorem sRScoreMoments_of_pair (hp : SRScorePairStatement)
    (ht : SRScoreTranslateStatement) : SRScoreMomentsStatement := by
  intro p D d L i hD haux hscore hlaw m x s hs θ hθ
  have hfirst (y : Torus d L) : First 2 (sRScorePower m y s 0 1) :=
    (hp d L m 2 y s 0 1 (by omega) (by omega)).1
  have hM : 0 ≤ rowMoment p i m s := by
    obtain ⟨q,hq,_,he⟩ := hlaw.1 2
    change 0 ≤ expect p i ∅ (sRScorePower m 0 s 0 1)
    rw [he _ (hfirst 0)]
    exact Finset.sum_nonneg fun z _ =>
      mul_nonneg (hq z) (pow_nonneg (abs_nonneg _) _)
  refine ⟨hM, mul_nonneg hD.le hM, ?_⟩
  intro H a a' haa' ha'
  obtain ⟨hslots, hrel⟩ := hp d L m H x s a a' haa' ha'
  refine ⟨hslots, ?_⟩
  let E : Test d L → ℝ := fun V => along p i ∅ x s V θ
  change E _ ≤ _
  rw [hrel E (hlaw.2 x s θ).2, ← ht p d L i haux m x s (hfirst 0)]
  exact (hscore i ∅ x s hs).2 _ (hfirst x) (fun _ => pow_nonneg (abs_nonneg _) _) θ hθ

theorem sRScorePeel_of_count (hr : SRScoreRowsStatement) (ht : SRScoreTriangleStatement)
    (hc : SRScoreCountStatement) : SRScorePeelStatement := by
  intro d L H h x s w B hh hw hB hv
  exact (ht hr d L H h x s w hw).trans (hc H h _ B hh hB hv)

theorem sRScoreEstimate_of_products (hsup : SRScoreSupportStatement)
    (hp : SRScorePeelStatement) (hi : SRScoreInductionStatement)
    (hw : SRScoreWeightStatement) : SRScoreEstimateStatement := by
  intro d L H n j x s U E t B hH hU hfin ht hcharge
  obtain ⟨q,hq,_,he⟩ := hfin H
  have hfirst : First H (sRScoreWord n j x s U) := fun σ τ hagree =>
    hsup d L n j x s U hU σ τ (fun r hr => hagree r (hr.trans_le hH))
  rw [he _ hfirst]
  apply hw d L H n j x s U q t B hq ht
  exact hi hp d L H n j x s (fun z => q z * |U (sRFill z)|) B hH
    (fun z => mul_nonneg (hq z) (abs_nonneg _)) hcharge.1 (hcharge.2 q hq he)

theorem sRScoreJets_of_estimate (hsup : SRScoreSupportStatement)
    (hiter : SRScoreIterationStatement) (hr : SRScoreRowsStatement)
    (hmom : SRScoreMomentsStatement) (hest : SRScoreEstimateStatement)
    (hcrude : SRScoreCrudeStatement) (hmean : SRScoreMeanStatement)
    (htop : SRScoreTopStatement) (hcost : SRScoreCostsStatement) : SRScoreJetsStatement := by
  intro p D hD
  obtain ⟨C,hC,hcosts⟩ := hcost p.t D p.ht hD
  refine ⟨C,hC,?_⟩
  intro d L i haux hscore hlaw n x s hn hs U hU
  obtain ⟨hsmooth,hder⟩ := hiter p D d L i hscore n x s U hn hs hU
  refine ⟨hsmooth,?_⟩
  intro m hm
  let H := n+4*m
  obtain ⟨hlo,hhi⟩ := hcosts n m hn hm
  constructor
  · intro j hj
    have hUH : First H U := fun σ τ hagree =>
      hU σ τ (fun r hr => hagree r (hr.trans_le (Nat.le_add_right n (4*m))))
    obtain ⟨habs,hcharge⟩ := hcrude hr d L H j x s U (expect p i ∅) hUH hlaw.1
    have hzero := ((hscore i ∅ x s hs).1 (n+2*j) _ (by omega)
      (hsup d L n j x s U hU)).2.2.1
    rw [hder j 0 (left_mem_Icc.mpr zero_le_one), hzero]
    refine (hest d L H n j x s U _ p.t _ (by dsimp [H]; omega) hU hlaw.1 p.ht.le hcharge).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlo j hj) habs
  · intro hu θ hθ
    let E : Test d L → ℝ := fun V => along p i ∅ x s V θ
    have hfin : sRFinite E := (hlaw.2 x s θ).1
    obtain ⟨hM,hpair⟩ := hmom p D d L i hD haux hscore hlaw m x s hs θ hθ
    have hcharge := htop hmean d L H m x s U E _ (by omega) hu hfin hpair
    rw [hder (2*m) θ hθ]
    refine (hest d L H n (2*m) x s U E p.t _ (by dsimp [H]; omega) hU hfin
      p.ht.le hcharge).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hhi hM

theorem sRScoreJets_of_children (hsup : SRScoreSupportStatement) (hw : SRScoreWithinStatement)
    (hshell : SRScoreShellStatement) (hk : SRScoreKernelFromShellStatement)
    (hr : SRScoreRowsFromKernelStatement) (hp : SRScorePairStatement)
    (ht : SRScoreTranslateStatement) (htri : SRScoreTriangleStatement)
    (hc : SRScoreCountStatement) (hi : SRScoreInductionStatement)
    (hweight : SRScoreWeightStatement) (hcrude : SRScoreCrudeStatement)
    (hmean : SRScoreMeanStatement) (htop : SRScoreTopStatement)
    (hcost : SRScoreCostsStatement) : SRScoreJetsStatement := by
  have hrows := hr (hk hshell)
  have hpeel := sRScorePeel_of_count hrows htri hc
  exact sRScoreJets_of_estimate hsup (sRScoreIteration_of_within hsup hw) hrows
    (sRScoreMoments_of_pair hp ht) (sRScoreEstimate_of_products hsup hpeel hi hweight)
    hcrude hmean htop hcost

end Parisi
