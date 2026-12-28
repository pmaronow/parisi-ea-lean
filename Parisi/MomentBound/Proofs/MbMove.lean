module
public import Parisi.MomentBound.Statements.Rows

namespace Parisi.MomentBound.Proofs

private lemma sum_shift {d : Dim} {L : Side}
    (htr : ∀ x y z : Parisi.Torus d L,
      Parisi.torusK d L (x + z) (y + z) = Parisi.torusK d L x y)
    (x a : Parisi.Torus d L) (v : Parisi.Torus d L → ℝ) :
    ∑ z, Parisi.torusK d L a z * v (x + z) = ∑ w, Parisi.torusK d L (a + x) w * v w := by
  have h1 : ∑ z, Parisi.torusK d L a z * v (x + z)
      = ∑ w, Parisi.torusK d L a (w - x) * v w := by
    calc ∑ z, Parisi.torusK d L a z * v (x + z)
        = ∑ z, Parisi.torusK d L a z * v (z + x) :=
          Finset.sum_congr rfl (fun z _ => by rw [add_comm x z])
      _ = ∑ z, Parisi.torusK d L a (z + x - x) * v (z + x) := by simp
      _ = ∑ w, Parisi.torusK d L a (w - x) * v w :=
          Equiv.sum_comp (Equiv.addRight x) (fun w => Parisi.torusK d L a (w - x) * v w)
  have h2 : ∀ w : Parisi.Torus d L, Parisi.torusK d L a (w - x) = Parisi.torusK d L (a + x) w := by
    intro w
    have h := htr a (w - x) x
    rw [sub_add_cancel] at h
    exact h.symm
  rw [h1]
  simp only [h2]

private lemma act_move {d : Dim} {L : Side}
    (htr : ∀ x y z : Parisi.Torus d L,
      Parisi.torusK d L (x + z) (y + z) = Parisi.torusK d L x y)
    (σ : Parisi.Spatial.Config d L) (x y : Parisi.Torus d L) :
    Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u (Parisi.Spatial.move σ x) 0 1) y
      = Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ 0 1) (x + y) := by
  have h := sum_shift htr x y (Parisi.u σ 0 1)
  rw [add_comm y x] at h
  have hz : ∀ z : Parisi.Torus d L,
      Parisi.u (Parisi.Spatial.move σ x) 0 1 z = Parisi.u σ 0 1 (x + z) := fun z => rfl
  simp only [Parisi.Spatial.act, hz]
  exact h

private lemma mbX_apply {d : Dim} {L : Side} (σ : Parisi.Spatial.Config d L) (x : Parisi.Torus d L) :
    Parisi.mbX d L σ x
      = Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ 0 1) x
        - Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ 0 1) (x + Parisi.Spatial.unit d L)
        + Parisi.torusK d L 0 (Parisi.Spatial.unit d L)
          * (Parisi.u σ 0 1 x - Parisi.u σ 0 1 (x + Parisi.Spatial.unit d L)) := rfl

public theorem MbMove : Parisi.MbMoveStatement := by
  unfold Parisi.MbMoveStatement
  intro d L hK σ x
  unfold Parisi.mbKernelRows at hK
  have htr := hK.2.2
  have hu : ∀ z : Parisi.Torus d L,
      Parisi.u (Parisi.Spatial.move σ x) 0 1 z = Parisi.u σ 0 1 (x + z) := fun z => rfl
  simp only [mbX_apply, act_move htr, hu, zero_add, add_zero]

end Parisi.MomentBound.Proofs
