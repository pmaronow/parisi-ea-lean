module
public import Parisi.GuerraFinite.Statements.Images
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
open MeasureTheory
namespace Parisi
open Cascade Local

theorem gfTreeImage_of_rows (select : GFSelectStatement) (pack : GFPackStatement)
    (linear : GFTreeLinearStatement) (gram : GFTreeGramStatement) : GFTreeImageStatement := by
  intro V _ r d c h0 hg I _ x
  let S : GFCut r := fun i => Finset.univ.image (fun j => child (x j).1 i)
  have mem (j : I) (i : Fin r) : child (x j).1 i ∈ S i :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  obtain ⟨hm, he⟩ := select V r S
  obtain ⟨mu, hu⟩ := pack V (GFNodes S × V) (V → ℝ) (GFMarks V r)
    (iid V).toMeasure (gfNoise V r) id (gfSelect S) measurable_id Measure.map_id hm he
  exact ⟨V ⊕ (GFNodes S × V), inferInstance, _, fun j => gfTreeRow S d c (x j), mu, hu,
    fun ω j => linear V r S d c ω (x j) (mem j),
    fun j k => gram V r S d c h0 hg (x j) (x k) (mem j)⟩

theorem gfGaps_of_grid : GFGapsStatement := by
  intro r p q h
  have ht := p.ht
  have hq (i : Fin r) : (q i.castSucc).val ≤ (q i.succ).val := (h Fin.castSucc_lt_succ).le
  refine ⟨⟨by unfold gfY; positivity, fun i => sub_nonneg.mpr ?_⟩,
    ⟨mul_nonneg ht.le (q 0).property.1, fun i => sub_nonneg.mpr ?_⟩⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (q i.castSucc).property.1 (hq i) 2) ht.le)
      (by norm_num)
  · exact mul_le_mul_of_nonneg_left (hq i) ht.le

theorem gfImageA_of_tree (tree : GFTreeImageStatement) (pack : GFPackStatement)
    (add : GFAddColumnsStatement) (bond : GFCompletedGramStatement)
    (shared : GFSharedValuesStatement) : GFImageAStatement := by
  intro V _ _ _ r p q hq
  have hy := (gfGaps_of_grid r p q hq).1
  have him := add pack (GFState V r) (Edge V ⊕ Unit) (V → ℝ) (GFMarks V r)
    (iid V).toMeasure (gfNoise V r) (fun x => gfBondRow p x.2) _ _
    (tree V r (gfY p q) (fun _ _ => 1) hy.1 hy.2)
  have eq : gfCA (V := V) p q = fun x y : GFState V r =>
      lin (gfBondRow p x.2) (gfBondRow p y.2) +
        gfTreeCov (gfY p q) (fun _ _ => 1) x y := by
    funext x y
    unfold gfCA gfTreeCov lin
    rw [bond V p x.2 y.2, (shared r p q x.1 y.1).1]
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [eq]
  exact him

theorem gfImageB_of_tree (tree : GFTreeImageStatement) (shared : GFSharedValuesStatement) :
    GFImageBStatement := by
  intro V _ _ r p q hq
  have hz := (gfGaps_of_grid r p q hq).2
  have eq : gfCB (V := V) p q = gfTreeCov (gfZ p q) (fun σ i => sign (σ i)) := by
    funext x y
    have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
    unfold gfCB gfOverlap mean gfTreeCov lin
    rw [(shared r p q x.1 y.1).2]
    field_simp
  rw [eq]
  exact tree V r (gfZ p q) (fun σ i => sign (σ i)) hz.1 hz.2

end Parisi
