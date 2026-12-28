module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

private theorem sgCross_torusDist_comm {d : Dim} {L : Side}
    (x y : Parisi.Torus d L) :
    Parisi.torusDist x y = Parisi.torusDist y x := by
  unfold Parisi.torusDist
  exact Finset.sum_congr rfl (fun k _ => min_comm _ _)

private theorem sgCross_torusDist_axis_add {d : Dim} {L : Side}
    (i : Parisi.Axis d) (b : Parisi.Torus d L) :
    Parisi.torusDist ((Parisi.axis i : Parisi.Torus d L) + b) b = 1 := by
  have : Fact (1 < L.val) := ⟨by have := L.property; omega⟩
  have hax : (Parisi.axis i : Parisi.Torus d L) i = 1 := by
    simp [Parisi.axis]
  have e1 : ((Parisi.axis i : Parisi.Torus d L) + b) i - b i = 1 := by
    rw [Pi.add_apply, hax]; ring
  have e2 : b i - ((Parisi.axis i : Parisi.Torus d L) + b) i = -1 := by
    rw [Pi.add_apply, hax]; ring
  have hv1 : (1 : ZMod L.val).val = 1 := ZMod.val_one L.val
  have hv2 : (-1 : ZMod L.val).val ≠ 0 := by
    rw [Ne, ZMod.val_eq_zero]
    exact neg_ne_zero.mpr one_ne_zero
  unfold Parisi.torusDist
  rw [Finset.sum_eq_single i
    (fun k _ hk => by
      have h0 : (Parisi.axis i : Parisi.Torus d L) k = 0 := by
        simp [Parisi.axis, hk]
      simp [h0])
    (fun h => absurd (Finset.mem_univ i) h)]
  rw [e1, e2, hv1]
  omega

private theorem sgCross_sum_mem {d : Dim} {L : Side} {m : ℕ}
    (W : Finset (Parisi.Torus d L)) (q : Fin m → Parisi.Axis d) (j l : Fin m)
    (h : j < l) :
    (Parisi.axis (q j) : Parisi.Torus d L) + Parisi.axis (q l) ∈
      Parisi.sgStar W q j := by
  unfold Parisi.sgStar
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_right
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)

private theorem sgCross_center_mem {d : Dim} {L : Side} {m : ℕ}
    (W : Finset (Parisi.Torus d L)) (q : Fin m → Parisi.Axis d) (j : Fin m) :
    (Parisi.axis (q j) : Parisi.Torus d L) ∈ Parisi.sgStar W q j := by
  unfold Parisi.sgStar
  exact Finset.mem_insert_self _ _

public theorem sgCross : Parisi.sgCrossStatement := by
  unfold Parisi.sgCrossStatement
  intro _hG d L m W q j l hjl
  rcases lt_or_gt_of_ne hjl with h | h
  · refine ⟨(Parisi.axis (q j) : Parisi.Torus d L) + Parisi.axis (q l),
      sgCross_sum_mem W q j l h, Parisi.axis (q l),
      sgCross_center_mem W q l, ?_⟩
    exact sgCross_torusDist_axis_add (q j) (Parisi.axis (q l))
  · refine ⟨Parisi.axis (q j), sgCross_center_mem W q j,
      (Parisi.axis (q l) : Parisi.Torus d L) + Parisi.axis (q j),
      sgCross_sum_mem W q l j h, ?_⟩
    rw [sgCross_torusDist_comm]
    exact sgCross_torusDist_axis_add (q l) (Parisi.axis (q j))

end Parisi.StarGeometry.Proofs
