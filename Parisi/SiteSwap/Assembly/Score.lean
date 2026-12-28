module
public import Parisi.SiteSwap.Statements.Score

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial

theorem siteSwapMajorant_of_pair_triangle (hp : siteSwapAbsPairStatement)
    (ht : siteSwapTriangleStatement) : siteSwapMajorantStatement := by
  intro d L x s F hF σ
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hF σ)).trans
    (ht (pairScore x s σ) (fun a b => siteSwapAbsRow x s a b σ) (hp d L x s σ))

theorem siteSwapScoreIntegral_of_majorant_mass (hm : siteSwapMajorantStatement)
    (hi : siteSwapMassIntegralStatement) (hc : siteSwapCountStatement) :
    siteSwapScoreIntegralStatement := by
  intro d L x s F hF μ hscore hrow heq
  obtain ⟨hI, hsum⟩ := hi _ μ (siteSwapAbsRow x s) hrow
  refine abs_integral_le_integral_abs.trans
    ((integral_mono hscore.abs (hI.const_mul 2) (hm d L x s F hF)).trans_eq ?_)
  rw [integral_const_mul, hsum, hc _ _ heq, ← mul_assoc]
  norm_num

end Parisi
