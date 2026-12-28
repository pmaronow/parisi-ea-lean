module
public import Parisi.AuxPath.Statements.Aggregate

namespace Parisi.AuxPath.Proofs

private lemma centered_isProjection {d : Dim} {L : Side}
    (hS : Parisi.Spatial.SpectrumFacts d L) :
    Parisi.Spatial.IsProjection (Parisi.Spatial.centered d L) :=
  hS.2.2.2.2.2.1

private lemma sum_three_comm {α : Type*} [Fintype α] (F : α → α → α → ℝ) :
    ∑ x, ∑ y, ∑ z, F x y z = ∑ y, ∑ z, ∑ x, F x y z :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

private lemma column_mul_eq {α : Type*} [Fintype α] (D : α → α → ℝ)
    (hsymm : ∀ x y, D x y = D y x)
    (hmul : ∀ y z, ∑ w, D y w * D w z = D y z) (y z : α) :
    ∑ x, D x y * D x z = D y z := by
  rw [← hmul y z]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hsymm x y]

private lemma sq_norm_act_eq {α : Type*} [Fintype α] (D : α → α → ℝ)
    (hsymm : ∀ x y, D x y = D y x)
    (hmul : ∀ y z, ∑ w, D y w * D w z = D y z) (v : α → ℝ) :
    ∑ x, (∑ y, D x y * v y) ^ 2 = ∑ x, ∑ y, D x y * (v x * v y) := by
  have key : ∀ x, (∑ y, D x y * v y) ^ 2
      = ∑ y, ∑ z, D x y * D x z * (v y * v z) := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    ring
  calc ∑ x, (∑ y, D x y * v y) ^ 2
      = ∑ x, ∑ y, ∑ z, D x y * D x z * (v y * v z) :=
        Finset.sum_congr rfl (fun x _ => key x)
    _ = ∑ y, ∑ z, ∑ x, D x y * D x z * (v y * v z) :=
        sum_three_comm (fun x y z => D x y * D x z * (v y * v z))
    _ = ∑ y, ∑ z, (∑ x, D x y * D x z) * (v y * v z) := by
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
        rw [Finset.sum_mul]
    _ = ∑ y, ∑ z, D y z * (v y * v z) := by
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
        rw [column_mul_eq D hsymm hmul y z]
    _ = ∑ x, ∑ y, D x y * (v x * v y) := rfl

public theorem auxPathProjectorForm : Parisi.auxPathProjectorFormStatement := by
  unfold Parisi.auxPathProjectorFormStatement
  intro d L hS v
  have hP := centered_isProjection hS
  have hsymm : ∀ x y, Parisi.Spatial.centered d L x y = Parisi.Spatial.centered d L y x :=
    hP.1
  have hmul : ∀ y z, ∑ w, Parisi.Spatial.centered d L y w * Parisi.Spatial.centered d L w z
      = Parisi.Spatial.centered d L y z :=
    fun y z => congrFun (congrFun hP.2.1 y) z
  exact sq_norm_act_eq (Parisi.Spatial.centered d L) hsymm hmul v

end Parisi.AuxPath.Proofs
