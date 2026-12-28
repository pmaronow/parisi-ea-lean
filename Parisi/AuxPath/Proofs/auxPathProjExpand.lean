module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

private lemma projectedDifference_allPlus_apply {d : Parisi.Dim} {L : Parisi.Side} (k : ℕ)
    (z : Parisi.Spatial.Inputs d L → ℝ) (x : Parisi.Torus d L) :
    Parisi.Spatial.projectedDifference k z (Parisi.Local.allPlus (Parisi.Torus d L)) x =
      ∑ y, Parisi.Spatial.centered d L x y *
        (Parisi.Spatial.increment (Parisi.Spatial.pathPart z) k y -
          Parisi.Spatial.increment (Parisi.Spatial.pathPart z) (k + 1) y) := by
  simp [Parisi.Spatial.projectedDifference, Parisi.Spatial.act, Parisi.Spatial.signedVec,
    Parisi.Local.allPlus, Parisi.sign]

private lemma site_sum_eq {d : Parisi.Dim} {L : Parisi.Side} (k : ℕ)
    (z : Parisi.Spatial.Inputs d L → ℝ) (x y : Parisi.Torus d L) :
    Parisi.Spatial.centered d L x y *
        (Parisi.Spatial.increment (Parisi.Spatial.pathPart z) k y -
          Parisi.Spatial.increment (Parisi.Spatial.pathPart z) (k + 1) y) =
      ∑ i : Fin (Parisi.Spatial.depth d),
        Parisi.Spatial.centered d L x y *
          ((if i.val + 1 = k then 1 else 0) - (if i.val + 1 = k + 1 then 1 else 0)) *
            z (Sum.inr (i, y)) := by
  simp only [Parisi.Spatial.increment, Parisi.Spatial.pathPart]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

public theorem auxPathProjExpand : Parisi.auxPathProjExpandStatement := by
  unfold Parisi.auxPathProjExpandStatement
  intro d L k x
  funext z
  show Parisi.Spatial.projectedDifference k z (Parisi.Local.allPlus _) x =
    Parisi.Local.lin (Parisi.auxPathProjCoeff k x) z
  rw [projectedDifference_allPlus_apply]
  simp only [Parisi.Local.lin]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right]
  simp only [Parisi.auxPathProjCoeff, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact site_sum_eq k z x y

end Parisi.AuxPath.Proofs
