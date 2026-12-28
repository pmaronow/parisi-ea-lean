module
public import Parisi.MixedPairs.Statements.Range
public import Parisi.Core.Interface
public import Parisi.Spatial.Interface

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Contracts Spatial

theorem mixedPairsRange_of_coherence (hc : CoherenceStatement) (hs : ScalesStatement)
    (hcancel : MixedPairsScaleCancelStatement) : MixedPairsRangeStatement := by
  intro p a ha
  have hb : 0 < 2 * a + 1 := add_pos (mul_pos zero_lt_two ha) zero_lt_one
  refine (hc p (2 * a + 1) hb).mono ?_
  intro d hd L x y hdist i j hij
  obtain ⟨h₁, h₂, hlen⟩ := hd L x y i j hij
  refine (h₁.trans h₂).trans (add_le_add le_rfl ?_)
  have hr : 0 ≤ (torusDist x y : ℝ) := Nat.cast_nonneg _
  have hsq := hlen.trans (pow_le_pow_left₀ hr hdist 2)
  have hinv : 0 ≤ (scale d (2 * a + 1))⁻¹ := inv_nonneg.mpr (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_right hsq hinv).trans_eq (hcancel d (hs.1 d) a)

theorem mixedPairsDecay_of_scales (hs : ScalesStatement) (hη : MixedPairsEtaStatement)
    (hcost : MixedPairsCostLimitStatement) : MixedPairsDecayStatement :=
  fun C => hcost C eta (fun d => scale d 1) hη (hs.2 1 zero_lt_one).1

end Parisi
