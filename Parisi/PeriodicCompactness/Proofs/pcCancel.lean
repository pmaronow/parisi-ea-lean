module
public import Parisi.PeriodicCompactness.Statements.Lift

namespace Parisi.PeriodicCompactness.Proofs

open Parisi

private theorem pcCoupling_ne_zero (p : Parisi.Parameters) (d : Parisi.Dim) :
    Parisi.coupling p d ≠ 0 := by
  unfold Parisi.coupling
  apply ne_of_gt
  apply Real.sqrt_pos.2
  apply div_pos p.ht
  have hd : (0 : ℝ) < (d.val : ℝ) := Nat.cast_pos.mpr (PNat.pos d)
  positivity

private theorem pcSite_eq (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side)
    (ω : SpinGlass.Disorder (Parisi.Torus d L)) (σ : Parisi.Spin (Parisi.Torus d L))
    (x : Parisi.Torus d L) :
    (SpinGlass.fieldValue ω x * Parisi.sign (σ x) +
        ∑ i : Parisi.Axis d, SpinGlass.bondValue ω (Parisi.pcPair (Parisi.pcTorusSteps d L) (x, i)) *
          Parisi.sign (σ x) * Parisi.sign (σ (x + Parisi.axis i))) =
      Parisi.pcRead p (Parisi.pcTorusSteps d L) ω x none * Parisi.sign (σ x) +
        Parisi.coupling p d * ∑ i : Parisi.Axis d,
          Parisi.pcRead p (Parisi.pcTorusSteps d L) ω x (some i) * Parisi.sign (σ x) *
            Parisi.sign (σ (x + Parisi.axis i)) := by
  have hc := pcCoupling_ne_zero p d
  simp only [Parisi.pcRead, Parisi.pcScale]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

public theorem pcCancel : Parisi.pcCancelStatement := by
  intro p d L ω
  funext σ
  unfold Parisi.pcDirected Parisi.energy
  exact Finset.sum_congr rfl fun x _ => pcSite_eq p d L ω σ x

end Parisi.PeriodicCompactness.Proofs
