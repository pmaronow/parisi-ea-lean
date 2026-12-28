module
public import Parisi.SwapRemainder.Statements.Split

namespace Parisi.SwapRemainder.Proofs

private theorem sr_compare_term {X : Type} [Fintype X] (v q U V : X → ℝ) (D : ℝ)
    (hv : ∀ z, 0 ≤ v z) (hvq : ∀ z, v z ≤ D * q z) (z : X) :
    v z * |U z| ≤ v z * |V z| + D * q z * |U z - V z| := by
  have hU : |U z| ≤ |V z| + |U z - V z| := by
    have h := abs_add_le (V z) (U z - V z)
    have e : V z + (U z - V z) = U z := by ring
    rw [e] at h
    exact h
  have hm : v z * |U z| ≤ v z * (|V z| + |U z - V z|) :=
    mul_le_mul_of_nonneg_left hU (hv z)
  have hd : v z * |U z - V z| ≤ D * q z * |U z - V z| :=
    mul_le_mul_of_nonneg_right (hvq z) (abs_nonneg _)
  have hs := mul_add (v z) (|V z|) (|U z - V z|)
  linarith

public theorem SRCompare : Parisi.SRCompareStatement := by
  unfold Parisi.SRCompareStatement
  intro X _ a u v q D hab hv hvq U V
  have h1 : |∑ z, a z * U z| ≤ ∑ z, |a z| * |U z| := by
    calc |∑ z, a z * U z| ≤ ∑ z, |a z * U z| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z, |a z| * |U z| := Finset.sum_congr rfl (fun z _ => abs_mul (a z) (U z))
  have h2 : ∀ z, |a z| * |U z| = u z * |U z| + v z * |U z| := fun z => by
    rw [hab z]; ring
  have h3 : ∑ z, v z * |U z| ≤ ∑ z, (v z * |V z| + D * q z * |U z - V z|) :=
    Finset.sum_le_sum (fun z _ => sr_compare_term v q U V D hv hvq z)
  have h4 : ∑ z, D * q z * |U z - V z| = D * ∑ z, q z * |U z - V z| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  calc |∑ z, a z * U z| ≤ ∑ z, |a z| * |U z| := h1
    _ = ∑ z, (u z * |U z| + v z * |U z|) := Finset.sum_congr rfl (fun z _ => h2 z)
    _ = (∑ z, u z * |U z|) + ∑ z, v z * |U z| := Finset.sum_add_distrib
    _ ≤ (∑ z, u z * |U z|) + ∑ z, (v z * |V z| + D * q z * |U z - V z|) :=
        add_le_add le_rfl h3
    _ = (∑ z, u z * |U z|) + ((∑ z, v z * |V z|) + D * ∑ z, q z * |U z - V z|) := by
        rw [Finset.sum_add_distrib, h4]
    _ = (∑ z, u z * |U z|) + (∑ z, v z * |V z|) + D * ∑ z, q z * |U z - V z| := by
        rw [add_assoc]

end Parisi.SwapRemainder.Proofs
