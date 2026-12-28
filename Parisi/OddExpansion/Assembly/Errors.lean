module
public import Parisi.OddExpansion.Statements.Errors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public section
namespace Parisi
open Spatial

theorem oeRank_of_log_exp (hlog : oeLogRankStatement) (hexp : oeExpRankStatement) :
    oeRankStatement := by
  intro d L hd hs
  obtain ⟨hη, _, _, _, _, _, _, _, _, hop, _, hr⟩ := hs
  refine ⟨⟨hop.1, hη.2.le⟩, ?_⟩
  intro m hm p i
  exact (Real.sqrt_le_sqrt hr).trans
    ((hexp d m hd (hlog _ m hd hm.2)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hop.1))

theorem oeFreeBound_of_arithmetic (hword : oeWordStatement) (hw : oeWeightsStatement)
    (har : oeFreeArithmeticStatement) : oeFreeBoundStatement := by
  intro d L p i F c j m n v R hc hm hn hv he hr ho
  obtain ⟨hH, hW, hK⟩ := hword c n m hc hn hm
  obtain ⟨hu, hw₀, hh, hrw⟩ := hw d L p i j m he hr
  have hZ : 1 + 3*(R:ℝ) ≤ (1 + 3*(R:ℝ))^m :=
    le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (by omega)
  exact har _ _ _ _ (Real.sqrt (g p d L i)) (rms p i F) _
    (wordCost c n m) _ _ _ _ _ hu ho hw₀ hh (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hrw
    (by unfold wordCost; positivity) hH hW (by positivity) hK (by exact_mod_cast hv)
    (Nat.cast_nonneg R) hZ

theorem oeFreeError_of_exchange (hx : oeExchangeStatement) (hb : oeFreeBoundStatement) :
    oeFreeErrorStatement := by
  intro d L p i F c j m n v R hc hm hn hv he hr ho P X U V Y hs ht hy
  exact (hx P X U V Y _ _ _ hs ht hy).trans (hb d L p i F c j m n v R hc hm hn hv he hr ho)

theorem oePinError_of_exchange (hx : oeExchangeStatement) (hb : oePinBoundStatement) :
    oePinErrorStatement := by
  intro d L p i m S T hS hT hr P X U V hs ht
  exact (hx P X U V 0 _ (budget d T m * (eta d * hMoment p d L i m + Real.sqrt (rho d L))) 0 hs (by simpa only [sub_zero] using ht) (by simp)).trans (hb d L p i m S T hS hT hr)

theorem oePinTotal_of_factor (hf : oePinFactorStatement) (hp : oePinProductStatement) :
    oePinTotalStatement := by
  intro d L p i S T A m b n v R he hr
  exact hp d L p i S T A m v (hf d A m b n v R he) hr

end Parisi
