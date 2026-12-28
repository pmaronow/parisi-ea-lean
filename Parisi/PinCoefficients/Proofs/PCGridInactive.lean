module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open Parisi

variable {d : Dim} {L : Side}

private theorem pcgi_torusK_zero {x i : Torus d L} (h : torusDist x i ≠ 1) :
    torusK d L x i = 0 := by
  simp [torusK, h]

private theorem pcgi_dist_ne_one
    (hsym : ∀ x y : Torus d L, torusDist x y = torusDist y x)
    (hnb : ∀ x y : Torus d L, y ∈ (neighbors x).val ↔ torusDist x y = 1)
    {x i : Torus d L} (hxN : x ∉ (neighbors i).val) :
    torusDist x i ≠ 1 := by
  intro h
  apply hxN
  rw [hnb i x]
  exact (hsym i x).trans h

private theorem pcgi_not_mem {B : Finset (Torus d L)} {x : Torus d L}
    (hx : x ∉ PC.gridSites B) :
    x ∉ B ∧ ∀ i ∈ B, x ∉ (neighbors i).val := by
  refine ⟨fun h => hx ?_, fun i hi h => hx ?_⟩
  · unfold PC.gridSites
    exact Finset.mem_union_left _ h
  · unfold PC.gridSites
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)

private theorem pcgi_edge_zero {x i : Torus d L} (hxi : torusDist x i ≠ 1)
    (hix : torusDist i x ≠ 1) (e : Edge (Torus d L)) (hx : x ∈ e.val)
    (hi : i ∈ e.val) (hne : i ≠ x) : edgeEntry (torusK d L) e = 0 := by
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hx
  rw [hw] at hi
  rcases Sym2.mem_iff.mp hi with h | h
  · exact absurd h hne
  · subst h
    unfold edgeEntry
    rw [hw]
    simp [pcgi_torusK_zero hxi, pcgi_torusK_zero hix]

public theorem PCGridInactive : Parisi.PCGridInactiveStatement := by
  intro p d L B hsym hnb
  unfold PC.gridInactive
  intro x hx
  obtain ⟨hxB, hxN⟩ := pcgi_not_mem hx
  have hxi : ∀ i ∈ B, torusDist x i ≠ 1 := fun i hi =>
    pcgi_dist_ne_one hsym hnb (hxN i hi)
  have hix : ∀ i ∈ B, torusDist i x ≠ 1 := fun i hi h =>
    hxi i hi ((hsym x i).trans h)
  constructor
  · unfold Spatial.tiltVar
    exact Finset.sum_eq_zero fun i hi => by
      rw [pcgi_torusK_zero (hix i hi), mul_zero]
  · intro z
    unfold Spatial.tiltField
    refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs with hc
    · exfalso
      obtain ⟨hinc, hxe⟩ := hc
      simp only [Spatial.incident, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
      obtain ⟨hpos, i, hi, hie⟩ := hinc
      have hne : i ≠ x := by
        intro h
        subst h
        exact hxB hi
      rw [pcgi_edge_zero (hxi i hi) (hix i hi) e hxe hie hne] at hpos
      exact lt_irrefl 0 hpos
    all_goals rfl

end Parisi.PinCoefficients.Proofs
