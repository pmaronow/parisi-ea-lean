module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

public theorem sgCover : Parisi.sgCoverStatement := by
  unfold Parisi.sgCoverStatement
  intro hG d L m W q j w hw
  have hgd := ((hG d).2.2 L).1
  have hnb := (((hG d).2.2 L).2.2.2.1 w).2
  have hmem : (axis (q j) : Torus d L) + w ∈ (neighbors w).val := by
    rw [add_comm]
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i : Axis d => w + (axis i : Torus d L)) (Finset.mem_univ (q j)))
  refine ⟨(axis (q j) : Torus d L) + w, ?_, ?_⟩
  · unfold Parisi.sgStar
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun w' : Torus d L => (axis (q j) : Torus d L) + w') hw))
  · exact (hgd.2.1 _ _).trans ((hnb _).1 hmem)

end Parisi.StarGeometry.Proofs
