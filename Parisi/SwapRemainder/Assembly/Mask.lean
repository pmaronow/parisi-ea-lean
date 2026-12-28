module
public import Parisi.SwapRemainder.Statements.Mask
import Mathlib.Tactic.NormNum

public section
namespace Parisi
open Spatial

theorem sRMaskScale_of_powers (hp : SRMaskPowersStatement)
    (ht : SRMaskThresholdStatement) : SRMaskScaleStatement := by
  intro A hA
  apply Filter.Eventually.mono (ht A hA)
  intro d hd
  refine ⟨hd.1, ?_⟩
  intro m q n v R j he hs hj
  exact (hp d A m q n v R j he hs hj).trans hd.2

theorem sRMaskVariation_of_atoms (hc : SRMaskCountStatement) (ha : SRMaskAtomStatement)
    (hl : SRMaskListStatement) : SRMaskVariationStatement := by
  intro d L F n R v b s sw σ hF hv
  apply hl d L F v b s sw σ hF.2
  intro a hmem
  obtain ⟨hu, hz, hw, _⟩ := hF.1 a hmem
  exact ⟨(hc d L a.offsets b s).1.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hw.trans hv)) zero_le_two),
    ha d L a n hu hz b s sw σ⟩

theorem sRMaskOperator_of_schur (hc : SRMaskCountStatement) (hv : SRMaskVariationStatement)
    (he : SRMaskErrorStatement) (hs : SRMaskSchurStatement)
    (hp : SRMaskPerturbStatement) : SRMaskOperatorStatement := by
  intro d L M F B b s sw σ n R v a c t hF hw hunit ha hM hm hct ht hat
  have hB := hc d L B b s
  obtain ⟨h, hsum, hbound⟩ := he d L M F B b s sw σ a v ha hM hunit hB.1 hB.2
    (hv d L F n R v b s sw σ hF hw)
  exact hp d L M _ (F.value σ) c t hm hct hunit (hs d L _ h t ht (hsum.trans hat) hbound)

theorem sRMaskNorm_of_operator (hop : SRMaskOperatorStatement)
    (heval : SRMaskEvaluateStatement) : SRMaskNormStatement := by
  intro A d L p i hd hc htools N m n v R b s B F hpin k sw hI hfix hU
  obtain ⟨ho, _, he, hF, hw, hj, _⟩ := hpin
  have hnode := ho.2.2.2.2.2.2.1
  have hlen := ho.2.2.2.2.2.2.2.2.1
  have hscale := hd.2 m B.card n v R (len N.chain) he ho.2.2.2.2.2.2.2.2.2.2 hlen.le
  have hψ := (htools.1 N.input n (2*R) hnode.2.1).2
  have hφ := (htools.1 F n R hF).2
  have hentry := ((hc.2 N.chain (b+b+s) n (2*R) hnode.1).2.2 hj).1
  apply htools.2.2.2 (n+k) _ _ (4 * eta d) hU hI (mul_nonneg (by norm_num) hd.1)
  intro σ
  obtain ⟨hM, hcol, _⟩ := (htools.2.1 N m n v R b s ho).2 σ
  have hwj : w d (len N.chain) = eta d := ite_eq_right hj.ne'
  rw [hwj] at hM hcol
  let c := if sw then 3 * eta d else 2 * eta d
  have hbase : OpBound (sRMaskBase N b s sw σ) c := by
    cases sw
    · exact hM
    · exact hcol
  have hcost : c ≤ 3 * eta d := by
    cases sw
    · exact mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 3) hd.1
    · exact le_rfl
  have hD := hop d L (sRMaskBase N b s sw σ) F B b s sw σ n R v
    ((2:ℝ)^(len N.chain) / d.val) c (eta d) hF (le_trans (Nat.le_add_right _ _) hw)
    (hφ σ) (div_nonneg (pow_nonneg zero_le_two _) (Nat.cast_nonneg _))
    (fun x y => (hentry (sRMaskMove sw b s y σ) x y).2) hbase hcost hd.1 hscale
  exact (heval d L N F B n k b s sw σ hfix hψ).trans
    ((htools.2.2.1 _ _ hD).2 (sRHits n k B σ))

theorem sRMask_of_estimates (hs : SRMaskScaleStatement) (hh : SRMaskHitsStatement)
    (hf : SRMaskSlotsStatement) (ha : SRMaskAverageStatement)
    (hn : SRMaskNormStatement) (ht : SRMaskApplyStatement) : SRMaskStatement := by
  intro A hA
  apply Filter.Eventually.mono (hs A hA)
  intro d hd p C L i hC hc hpath hlin htools htail N m n v R b s B F hpin k
  have ho := hpin.1
  obtain ⟨hI, hfix⟩ := hh d L B n k b s
  obtain ⟨hfirst, hfields⟩ := hf d L N F B n k b s hI
    (htools.1 F n R hpin.2.2.2.1).1 (htools.1 N.input n (2*R) ho.2.2.2.2.2.2.1.2.1).1
    (htools.2.1 N m n v R b s ho).1
  have hrms := hn A d L p i hd hc htools N m n v R b s B F hpin k
  rw [ha d L p i N F B m n k b s hlin ho.1 ho.2.1 ho.2.2.2.1 hfirst]
  exact ht d L p i C m n k R b s _ _ _ hC ho.1 ho.2.1 ho.2.2.2.1 ho.2.2.2.2.2.1 hd.1
    hpath.1 htail (hfields false) (hfields true) hI (fun _ _ => rfl)
    (hrms false hI hfix (hfields false)) (hrms true hI hfix (hfields true))

end Parisi
