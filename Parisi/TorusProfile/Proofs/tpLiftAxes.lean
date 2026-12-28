module
public import Parisi.TorusProfile.Statements.Bonds

namespace Parisi.TorusProfile.Proofs

open Parisi

private theorem tpAxisDist_eq_one {d : Dim} {L : Side} (hN : TPNeighbors d L)
    (x : Torus d L) (i : Axis d) :
    torusDist x (x + axis i) = 1 := by
  have hmem : x + axis i ∈ (neighbors x).val :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact (hN x (x + axis i)).mp hmem

private theorem tpAxisNotDiag {d : Dim} {L : Side}
    (hG : GraphDistance (torusDist (d := d) (L := L))) (hN : TPNeighbors d L)
    (x : Torus d L) (i : Axis d) :
    ¬ (Sym2.mk x (x + axis i)).IsDiag := by
  intro hdiag
  rw [Sym2.mk_isDiag_iff] at hdiag
  have h1 : torusDist x (x + axis i) = 1 := tpAxisDist_eq_one hN x i
  rw [← hdiag] at h1
  have h0 : torusDist x x = 0 := (hG.1 x x).mpr rfl
  omega

public theorem tpLiftAxes : Parisi.tpLiftAxesStatement := by
  intro d L hG hN
  refine ⟨fun q => ⟨Sym2.mk q.1 (q.1 + axis q.2), tpAxisNotDiag hG hN q.1 q.2⟩, ?_⟩
  intro q
  rfl

end Parisi.TorusProfile.Proofs
