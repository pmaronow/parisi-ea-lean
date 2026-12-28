module
public import Parisi.ProfileLimit.Statements.Translation
public import Parisi.ProfileLimit.Statements.Sampling
public import Parisi.ProfileLimit.Statements.Arrays
public import Parisi.Core.Interface
public import Parisi.Local.Interface

public section
open MeasureTheory
namespace Parisi
open Local Contracts

theorem plimShiftWindow_of_weighted (hg : GeometryStatement) (ht : TorusProfileStatement)
    (hs : plimShiftWeightedStatement) : plimShiftWindowStatement := by
  intro d L a x σ
  have hd := ((hg d).2.2 L).2.2.2.2.1

  have hw := (ht ⟨1, 1, zero_lt_one, zero_lt_one⟩ d L).2.2.1
  funext i j
  apply Subtype.ext
  exact ((hw x).2.2.2 _ i j).symm.trans
    ((hs d L hd a x σ i j).trans ((hw (a+x)).2.2.2 σ i j))

theorem plimCenter_of_shift (ht : TorusProfileStatement) (hb : plimBlockTestStatement)
    (hl : plimSampleStatement) (hs : plimShiftWindowStatement) : plimCenterStatement := by
  intro p n F d L x y
  let g : C(Arr, ℝ) := ⟨fun R => F (block n R), (hb 1 n F).1⟩
  let S := fun (σ : Spin (Torus d L)) z => σ (y-x+z)
  have h := hl (Torus d L) (finite p d L) S (measurable_of_finite _)
    ((ht p d L).2.2.2 (y-x)) (neighbors x) g
  refine h.trans (congrArg (average (finite p d L)) ?_)
  funext σ
  exact congrArg g ((hs d L (y-x) x σ).trans (by rw [sub_add_cancel]))

theorem plimFullWindow_of_profile (ht : TorusProfileStatement) (hp : ProfileStatement)
    (hb : plimBlockTestStatement) (he : plimEnclosureStatement) :
    plimFullWindowStatement := by
  intro p n F d L x
  let g : C(Arr, ℝ) := ⟨fun R => F (block n R), (hb 1 n F).1⟩
  obtain ⟨hv, hP, hw, _⟩ := ht p d L
  have hr : ∀ i, row (torusK d L) i ≤ plimUnit.val := fun i => (hw i).1.le
  have h := (((hp p _ (torusK d L) plimUnit hv hr).1 x).2.2.2.2.1 g).1
  rw [hP] at h
  refine h.trans (congrArg (average (finite p d L)) ?_)
  funext σ
  apply congrArg g
  funext i j
  exact (congrArg (clip plimUnit) ((hw x).2.2.2 σ i j)).trans (he.2.1 _)

theorem plimDomination_of_center (hc : plimCenterStatement) (hf : plimFullWindowStatement)
    (he : plimEnclosureStatement) (hm : plimMeanConstStatement) : plimDominationStatement := by
  intro p n F d L x
  let b := |plimExpectation p F d L x - lawTest F (rpc (parisiMeasure p))|
  refine (hm (Torus d L) (fun _ => b) b (fun _ => rfl)).ge.trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  dsimp only [b]
  rw [hf p n F d L i, hc p n F d L x i, he.2.2]
  exact le_add_of_nonneg_right (abs_nonneg _)

end Parisi
