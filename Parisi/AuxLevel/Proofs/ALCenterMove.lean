module
public import Parisi.AuxLevel.Statements.Spatial

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem torusDist_add_right (z x y : Torus d L) :
    torusDist (x + z) (y + z) = torusDist x y := by
  unfold torusDist
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

private theorem torusK_add_right (z x y : Torus d L) :
    torusK d L (x + z) (y + z) = torusK d L x y := by
  unfold torusK
  rw [torusDist_add_right]

private theorem rowsum_add (z x : Torus d L) :
    ∑ y, torusK d L (x + z) y = ∑ y, torusK d L x y := by
  calc ∑ y, torusK d L (x + z) y
      = ∑ y, torusK d L (x + z) (y + z) :=
        (Equiv.sum_comp (Equiv.addRight z) (fun y => torusK d L (x + z) y)).symm
    _ = ∑ y, torusK d L x y :=
        Finset.sum_congr rfl fun y _ => torusK_add_right z x y

private theorem act_sub_const (M : Mat d L) (w : Vec d L) (c : ℝ) :
    act M (fun x => w x - c) = fun x => act M w x - c * ∑ y, M x y := by
  funext x
  simp only [act, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

private theorem act_centered_eq (v : Vec d L) :
    act (centered d L) v =
      fun x => act (high d L) v x - ((Fintype.card (Torus d L) : ℝ))⁻¹ * ∑ y, v y := by
  funext x
  simp only [act, centered, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem diff_sub_rowsum (s : Torus d L) (w : Vec d L) (c : ℝ) :
    diff s (fun x => w x - c * ∑ y, torusK d L x y) = diff s w := by
  funext x
  simp only [diff]
  rw [rowsum_add s x]
  ring

private theorem act_diff_comm (M : Mat d L) (hM : ∀ x y z, M (x + z) (y + z) = M x y)
    (s : Torus d L) (w : Vec d L) :
    act M (diff s w) = diff s (act M w) := by
  funext x
  have hMs : ∀ y, M (x + s) y = M x (y - s) := fun y => by
    have h := hM x (y - s) s
    rwa [sub_add_cancel] at h
  have hsum : ∑ y, M x y * w (y + s) = ∑ y, M (x + s) y * w y := by
    have e := Equiv.sum_comp (Equiv.addRight s) (fun y => M x (y - s) * w y)
    simp only [Equiv.coe_addRight, add_sub_cancel_right] at e
    calc ∑ y, M x y * w (y + s) = ∑ y, M x (y - s) * w y := e
      _ = ∑ y, M (x + s) y * w y :=
        Finset.sum_congr rfl fun y _ => by rw [hMs y]
  simp only [act, diff, mul_sub, Finset.sum_sub_distrib]
  rw [hsum]

private theorem act_mul (A B : Mat d L) (v : Vec d L) :
    act (mul A B) v = act A (act B v) := by
  funext x
  simp only [act, mul, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_comm).trans (Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun y _ => by ring)

public theorem ALCenterMove : Parisi.ALCenterMoveStatement := by
  unfold Parisi.ALCenterMoveStatement
  intro d L _ hS s v
  have hP : IsProjection (high d L) := hS.2.2.2.1
  have hT : ∀ x y z, high d L (x + z) (y + z) = high d L x y := hP.2.2.2.1
  have hC : mul (high d L) (torusK d L) = mul (torusK d L) (high d L) := hP.2.2.2.2.2
  unfold Parisi.alHigh
  rw [act_centered_eq v, act_sub_const, diff_sub_rowsum]
  calc act (high d L) (diff s (act (torusK d L) v))
      = diff s (act (high d L) (act (torusK d L) v)) := act_diff_comm _ hT s _
    _ = diff s (act (mul (high d L) (torusK d L)) v) := by rw [act_mul]
    _ = diff s (act (mul (torusK d L) (high d L)) v) := by rw [hC]
    _ = diff s (act (torusK d L) (act (high d L) v)) := by rw [act_mul]

end Parisi.AuxLevel.Proofs
