module
public import Parisi.Geometry.Statements.Paths

public section
namespace Parisi

theorem geoProductLaws : GeoProductLawsStatement := by
  intro d R c hc
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold geoSum
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp only [Finset.mem_univ, forall_const, hc.1, funext_iff]
  · intro x y
    exact Finset.sum_congr rfl (fun i _ => hc.2.1 (x i) (y i))
  · intro x y z
    unfold geoSum
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => hc.2.2 (x i) (y i) (z i))

theorem geoProductDescent_of_updates (hu : GeoUpdateUnitStatement)
    (hr : GeoUpdateRemainingStatement) : GeoProductDescentStatement := by
  intro d R c hc hd x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  obtain ⟨a, h₁, h₂⟩ := hd (x i) (y i) hi
  exact ⟨Function.update x i a, hu d R c hc x i a h₁, hr d R c x y i a h₂⟩

theorem geoGraphByDescent_of_walks (hc : GeoConsStatement)
    (hw : GeoWalkInductionStatement) : GeoGraphByDescentStatement := by
  intro V D h hd
  exact ⟨h.1, h.2.1, h.2.2, hw V D h.1 hd (hc V D)⟩

theorem geoProductGraph_of_descent (hl : GeoProductLawsStatement)
    (hd : GeoProductDescentStatement) (hg : GeoGraphByDescentStatement) :
    GeoProductGraphStatement := by
  intro d R c h hs
  exact hg _ _ (hl d R c h) (hd d R c (fun r => (h.1 r r).mpr rfl) hs)

theorem geoProductGraph_of_leaves (hc : GeoConsStatement) (hw : GeoWalkInductionStatement)
    (hu : GeoUpdateUnitStatement) (hr : GeoUpdateRemainingStatement) :
    GeoProductGraphStatement :=
  geoProductGraph_of_descent geoProductLaws (geoProductDescent_of_updates hu hr)
    (geoGraphByDescent_of_walks hc hw)

end Parisi
