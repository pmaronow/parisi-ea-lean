module
public import Parisi.SwapRemainder.Statements.Package
public import Parisi.Packages.Interface
import Mathlib.Tactic.NormNum

public section
noncomputable section
open Filter
namespace Parisi
open Spatial Contracts

theorem sRCommon_of_estimates (hlaw : SRLawStatement) (hj : SRScoreJetsStatement)
    (hsign : SRSignedStatement) (hlin : SRLinearStatement) (ht : SRTailStatement)
    (hraise : SRTailRaiseStatement) (htools : SROddToolsStatement)
    (hodd : SROddTailStatement) : SRCommonStatement := by
  intro hcol hchain hscore haux hr p
  obtain ⟨D,hD,hsc⟩ := hscore.1 p.t p.ht
  obtain ⟨C,hC,hjet⟩ := hj p D hD
  have h₂ : 0 < 2*C := mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one hC)
  refine ⟨6*(2*C), mul_pos (by norm_num) h₂, ?_⟩
  apply Filter.Eventually.mono ((hchain.2.1.and hcol.1).and ((hchain.2.2 p).and htools))
  intro d hd L i
  have ha := haux p d L
  have law := hlaw hr p d L i ha
  have sc := hsc p rfl d L
  have signed := hsign p C d L i hC law (hjet d L i ha sc law) (hd.2.1 L i)
  have lin := hlin p (2*C) d L i signed
  have tail := ht p D (2*C) d L i h₂ sc law signed
  have tools := hd.2.2 p L i (hd.1.1 L) (hd.1.2 L) law
  exact ⟨hd.1.1 L, law, lin, tools, hraise p _ d L i tail,
    hodd p _ d L i h₂ law lin tools tail⟩

theorem sRPinned_of_sum (hm : SRMaskStatement) (hscale : SRMaskScaleStatement)
    (hsum : SRPinSumStatement) : SRPinnedStatement := by
  intro hp p C hC hcommon A hA
  obtain ⟨K,hK⟩ := exists_nat_ge (8*C)
  let J := max (A+1) (max 8 K)
  have hAJ : A+1 ≤ J := le_max_left _ _
  have h8 : 8 ≤ J := le_trans (le_max_left 8 K) (le_max_right _ _)
  have hCJ : 8*C ≤ J := hK.trans (Nat.cast_le.mpr
    ((le_max_right 8 K).trans (le_max_right _ _)))
  obtain ⟨c,_,_,hw⟩ := hp p
  obtain ⟨D,hD,hw'⟩ := hw J (le_trans (by norm_num : 1 ≤ (8:ℕ)) h8)
  refine ⟨D + 2*(A:ℝ)^2, add_pos_of_pos_of_nonneg hD (mul_nonneg zero_le_two (sq_nonneg _)), ?_⟩
  apply Filter.Eventually.mono (hcommon.and ((hm A hA).and (hscale A hA)))
  intro d hd L i
  obtain ⟨chain,law,lin,tools,tail,_⟩ := hd.1 L i
  exact hsum p C c D A J d L i hC hAJ h8 hCJ hd.2.2.1 law (hw' d L i)
    (hd.2.1 p C L i hC chain law lin tools tail)

theorem swapRemainder_of_common (hc : SRCommonStatement) (hp : SRPinnedStatement) :
    SwapRemainderPackageStatement := by
  intro col chain pins score aux rep p
  obtain ⟨C,hC,h⟩ := hc col chain score aux rep p
  exact ⟨C, hC, h.mono (fun _ hd L i => (hd L i).2.2.2.2), hp pins p C hC h⟩

end Parisi
