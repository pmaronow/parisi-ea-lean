module
public import Parisi.PinRemoval.Statements.Marks

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi.PinRemoval.Proofs

open Parisi Parisi.PinRemoval Parisi.Spatial Parisi.Cascade

variable {d : Dim} {L : Side}

private theorem summand_eq (S : Finset (Leaves d)) (B : Finset (Torus d L))
    (m : TreeMarks d L) (u : Pair d L S) (x : Torus d L) (q : ↥(nodes S)) :
    coeffs S u (q, x) * masked S B m (q, x) =
      if q.val.2 = child u.2.val q.val.1 then
        (Real.sqrt (delta d) * sign (u.1 x)) *
          ((if x ∈ B then 0 else 1) * flat m q.val x)
      else 0 := by
  by_cases h : q.val.2 = child u.2.val q.val.1
  · simp [coeffs, masked, variances, project, h]
  · simp [coeffs, h]

private theorem site_sum (S : Finset (Leaves d)) (hv : visits S)
    (B : Finset (Torus d L)) (m : TreeMarks d L) (u : Pair d L S) (x : Torus d L) :
    ∑ q : ↥(nodes S), coeffs S u (q, x) * masked S B m (q, x) =
      (Real.sqrt (delta d) * sign (u.1 x)) *
        ((if x ∈ B then 0 else 1) * ∑ i : Fin (depth d), m i (child u.2.val i) x) := by
  refine (Finset.sum_congr rfl fun q _ => summand_eq S B m u x q).trans ?_
  refine (hv u.2 (fun q => (Real.sqrt (delta d) * sign (u.1 x)) *
    ((if x ∈ B then 0 else 1) * flat m q x))).trans ?_
  simp only [Finset.mul_sum, flat]

private theorem path_site (B : Finset (Torus d L)) (m : TreeMarks d L)
    (a : Leaves d) (σ : Spin (Torus d L)) (x : Torus d L) :
    amp d L .auxiliary B x * pathAt (pathMarks a m) (depth d) x * sign (σ x) =
      (if x ∈ B then 0 else 1) *
        (Real.sqrt (delta d) * ∑ i : Fin (depth d), m i (child a i) x) * sign (σ x) := by
  have hsum : ∑ i : Fin (depth d), (if i.val < depth d then m i (child a i) x else 0) =
      ∑ i : Fin (depth d), m i (child a i) x :=
    Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have hamp : amp d L .auxiliary B x = if x ∈ B then 0 else 1 := by
    simp [amp]
  rw [hamp]
  simp only [pathAt, pathMarks]
  rw [hsum]

private theorem energy_aux (S : Finset (Leaves d)) (hv : visits S)
    (B : Finset (Torus d L)) (m : TreeMarks d L) (u : Pair d L S) :
    Parisi.Local.lin (coeffs S u) (masked S B m) = gain B m u.2.val u.1 := by
  unfold Parisi.Local.lin
  refine (Fintype.sum_prod_type_right _).trans ?_
  refine (Finset.sum_congr rfl fun x _ => site_sum S hv B m u x).trans ?_
  unfold gain twist
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [path_site]
  ring

public theorem pinRemovalEnergy : Parisi.pinRemovalEnergyStatement := by
  intro d L S hv B m u
  exact energy_aux S hv B m u

end Parisi.PinRemoval.Proofs
