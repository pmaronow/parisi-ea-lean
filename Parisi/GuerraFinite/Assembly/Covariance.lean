module
public import Parisi.GuerraFinite.Statements.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
open MeasureTheory
namespace Parisi
open Cascade

theorem gfCompletedGram_of_edges (edges : GFEdgeSquareStatement) (scale : GFBondScaleStatement) :
    GFCompletedGramStatement := by
  intro V _ _ _ p σ τ
  have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
  rw [scale V p σ τ, gfOverlap, mean, ← mul_div_cancel_left₀
    (∑ e : Edge V, edgeSign σ e * edgeSign τ e) (two_ne_zero : (2 : ℝ) ≠ 0), edges V σ τ]
  field_simp
  ring

theorem gfPrefix_of_block (blockEq : GFChildBlockStatement) (tel : GFTelescopeStatement) :
    GFPrefixStatement := by
  intro r α β
  obtain ⟨k, hk⟩ := blockEq r α β
  refine ⟨k, fun d => ?_⟩
  simpa only [gfShared, hk] using tel r d k

theorem gfSharedValues_of_prefix (pref : GFPrefixStatement) : GFSharedValuesStatement := by
  intro r p q α β
  obtain ⟨k, hk⟩ := pref r α β
  have hv : depthValue q α β = (q k).val := hk (fun j => (q j).val)
  rw [hk, hk, hv]
  exact ⟨rfl, rfl⟩

theorem gfCovOrder_of_telescope (tel : GFTelescopeStatement) : GFCovOrderStatement := by
  intro V _ _ r p q
  have sq (x y : GFState V r) : gfCA p q x y - gfCB p q x y =
      Fintype.card V * p.t / 2 * (gfOverlap x.2 y.2 - depthValue q x.1 y.1) ^ 2 := by
    unfold gfCA gfCB
    ring
  refine ⟨sq, fun x y => sub_nonneg.mp ?_, fun x => ?_⟩
  · rw [sq]
    have ht := p.ht
    positivity
  · have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
    have hs (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]
    have hR : gfOverlap x.2 x.2 = 1 := by simp [gfOverlap, mean, hs, hN]
    have hq : depthValue q x.1 x.1 = gfTop q := by
      simpa only [depthValue, gfTop, gfGap, ite_true, Fin.val_last, Fin.isLt] using
        tel r (fun j => (q j).val) (Fin.last r)
    refine ⟨?_, ?_, ?_⟩
    · simp only [gfCA, gfDA, hR, hq, one_pow]
    · simp only [gfCB, gfDB, hR, hq, mul_one]
    · rw [sq, hR, hq]
      exact le_rfl

end Parisi
