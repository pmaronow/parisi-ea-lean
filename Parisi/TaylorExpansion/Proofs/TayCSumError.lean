module
public import Parisi.TaylorExpansion.Statements.Correction

namespace Parisi.TaylorExpansion.Proofs

private lemma tayCSum_scale_cancel (d : Dim) (S : ℝ) :
    (d.val : ℝ) * S / (d.val : ℝ) = S :=
  mul_div_cancel_left₀ S (Nat.cast_pos.mpr d.property).ne'

private lemma tayCSum_abs_sub_le {d : Dim} {L : Side} (D : Finset (Torus d L)) (a e : ℝ)
    (u v : Torus d L → ℝ) (huv : ∀ h ∈ D, |u h - v h| ≤ a * e) :
    |(∑ h ∈ D, u h) - ∑ h ∈ D, v h| ≤ (D.card : ℝ) * a * e := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ h ∈ D, (u h - v h)| ≤ ∑ h ∈ D, |u h - v h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ D, a * e := Finset.sum_le_sum huv
    _ = (D.card : ℝ) * a * e := by rw [Finset.sum_const, nsmul_eq_mul]; ring

public theorem TayCSumError : Parisi.TayCSumErrorStatement := by
  unfold Parisi.TayCSumErrorStatement
  intro d L a e D f g hfg σ x
  rw [tayCSum_scale_cancel d]
  exact tayCSum_abs_sub_le D a e (fun h => f h σ x) (fun h => g h σ x)
    (fun h hh => hfg h hh σ x)

end Parisi.TaylorExpansion.Proofs
