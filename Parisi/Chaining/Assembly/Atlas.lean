module
public import Parisi.Chaining.Statements.Atlas
public import Parisi.Chaining.Statements.Bounds

public section
namespace Parisi
open MeasureTheory Contracts Local

theorem chainingWidth_of_gaussian_sup_majorizing (gauss : ChainingGaussianStatement)
    (supremum : ChainingSupStatement) (majorizing : ChainingMajorizingStatement) :
    ChainingWidthStatement := by
  intro hG
  obtain ⟨L, hL, hmaj⟩ := majorizing
  refine ⟨L, hL, ?_⟩
  intro J I _ _ _ _ a hd
  obtain ⟨hm, hi, hc, hmv, hgv, hdist⟩ := gauss hG J I a hd
  obtain ⟨_, hi', hw, hw0⟩ := supremum (J → ℝ) I (iid J) (fun i => lin (a i)) hm hi hc
  exact ⟨hi', hw, hw0, hmaj J I a hm hi hc hmv hgv hdist⟩

theorem chainingComparison_of_width_upper_sup_real (width : ChainingWidthStatement)
    (upper : ChainingUpperStatement) (supremum : ChainingSupStatement)
    (convertBound : ChainingRealStatement) : ChainingComparisonStatement := by
  intro hG
  obtain ⟨L, hL, hwidth⟩ := width hG
  refine ⟨10 * L, mul_pos (by norm_num) hL, ?_⟩
  intro J T I _ _ _ _ P r a hd hx ht
  have hint := fun i => (hx i).1
  have hcen := fun i => (hx i).2
  obtain ⟨_, hintX, _, hx0⟩ := supremum (T → ℝ) I P (fun i x => x (r i))
    (fun i => measurable_pi_apply (r i)) hint hcen
  obtain ⟨hintG, hw, hw0, hmaj⟩ := hwidth J I a hd
  refine ⟨hintX, hintG, ?_⟩
  by_cases hs : Subsingleton I
  · rw [hx0 hs, hw0 hs, mul_zero]
  · exact convertBound L _ _ _ hL hw (upper T I P r hint hcen ht) hmaj

end Parisi
