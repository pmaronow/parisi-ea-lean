module
public import Parisi.OddIteration.Statements.Envelope

namespace Parisi.OddIteration.Proofs

private theorem oiRadius_succ_eq (m R t : ℕ) :
    Parisi.oiRadius m R (t+1) = 8 * Parisi.oiRadius m R t + 4*m + 3 := rfl

private theorem oiRadius_zero_eq (m R : ℕ) :
    Parisi.oiRadius m R 0 = R := rfl

private theorem radius_ge (m R t : ℕ) : R ≤ Parisi.oiRadius m R t := by
  induction t with
  | zero => rw [oiRadius_zero_eq]
  | succ t ih =>
    rw [oiRadius_succ_eq]
    omega

private theorem radius_shift (m R t : ℕ) (hm : 1 ≤ m) :
    Parisi.oiRadius m R t + m ≤ 8^t * (R+m) := by
  induction t with
  | zero =>
    rw [oiRadius_zero_eq, pow_zero, one_mul]
  | succ t ih =>
    have key : (8:ℕ)^(t+1) * (R+m) = 8 * (8^t * (R+m)) := by ring
    rw [key, oiRadius_succ_eq]
    generalize 8^t * (R+m) = X at ih ⊢
    omega

private theorem count_four (m t : ℕ) (ht : t ≤ 10*m^2) :
    4*m*t ≤ 60*m^3 := by
  calc 4*m*t ≤ 4*m*(10*m^2) := Nat.mul_le_mul (le_refl _) ht
    _ = 40*m^3 := by ring
    _ ≤ 60*m^3 := Nat.mul_le_mul (by norm_num) (le_refl _)

private theorem count_six (m t : ℕ) (ht : t ≤ 10*m^2) :
    6*m*t ≤ 60*m^3 := by
  calc 6*m*t ≤ 6*m*(10*m^2) := Nat.mul_le_mul (le_refl _) ht
    _ = 60*m^3 := by ring

public theorem OiVDepth : Parisi.oiVDepthStatement := by
  unfold Parisi.oiVDepthStatement
  intro m n v R t hm ht
  have hm1 : 1 ≤ m := by omega
  refine ⟨radius_ge m R t, ?_, ?_, radius_shift m R t hm1⟩
  · show n + 4*m*t ≤ n + 60*m^3
    exact Nat.add_le_add_left (count_four m t ht) n
  · show v + 6*m*t ≤ v + 60*m^3
    exact Nat.add_le_add_left (count_six m t ht) v

end Parisi.OddIteration.Proofs
