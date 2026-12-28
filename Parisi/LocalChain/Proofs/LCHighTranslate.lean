module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

private theorem lcTranslate_neighbor_iff {d : Dim} {L : Side}
    (hG : Contracts.GeometryStatement) (x y : Torus d L) :
    y ∈ (neighbors x).val ↔ torusDist x y = 1 :=
  (((hG d).2.2 L).2.2.2.1 x).2 y

private theorem lcTranslate_add_invariant {d : Dim} {L : Side}
    (hG : Contracts.GeometryStatement) (x y z : Torus d L) :
    torusDist (x + z) (y + z) = torusDist x y :=
  ((hG d).2.2 L).2.2.2.2.1 x y z

private theorem lcTranslate_axis_of_dist {d : Dim} {L : Side}
    (hG : Contracts.GeometryStatement) (x y : Torus d L) (h : torusDist x y = 1) :
    (∃ i : Axis d, x + axis i = y) ∨ (∃ i : Axis d, x - axis i = y) := by
  have hmem : y ∈ (neighbors x).val := (lcTranslate_neighbor_iff hG x y).mpr h
  have hmem' : y ∈ (Finset.univ.image fun i : Axis d => x + axis i) ∪
      (Finset.univ.image fun i : Axis d => x - axis i) := hmem
  rcases Finset.mem_union.mp hmem' with h1 | h2
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
    exact Or.inl ⟨i, hi⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
    exact Or.inr ⟨i, hi⟩

public theorem LCHighTranslate : Parisi.LCHighTranslateStatement := by
  intro hG d L x y hxy
  rcases lcTranslate_axis_of_dist hG x y hxy with ⟨i, hi⟩ | ⟨i, hi⟩
  ·
    refine ⟨i, false, fun π h0 hπ hiso => ?_⟩
    have hπ' : π (Parisi.Spatial.unit d L) = axis i := by simpa using hπ
    refine ⟨π.trans (Equiv.addRight x), ?_, ?_, ?_⟩
    · show π 0 + x = x
      rw [h0, zero_add]
    · show π (Parisi.Spatial.unit d L) + x = y
      rw [hπ', add_comm]
      exact hi
    · intro u v
      show torusDist (π u + x) (π v + x) = torusDist u v
      rw [lcTranslate_add_invariant hG (π u) (π v) x, hiso u v]
  ·
    refine ⟨i, true, fun π h0 hπ hiso => ?_⟩
    have hπ' : π (Parisi.Spatial.unit d L) = -axis i := by simpa using hπ
    refine ⟨π.trans (Equiv.addRight x), ?_, ?_, ?_⟩
    · show π 0 + x = x
      rw [h0, zero_add]
    · show π (Parisi.Spatial.unit d L) + x = y
      rw [hπ', ← hi]
      abel
    · intro u v
      show torusDist (π u + x) (π v + x) = torusDist u v
      rw [lcTranslate_add_invariant hG (π u) (π v) x, hiso u v]

end Parisi.LocalChain.Proofs
