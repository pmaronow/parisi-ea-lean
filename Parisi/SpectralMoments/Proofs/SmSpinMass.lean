module
public import Parisi.SpectralMoments.Statements.Moments

namespace Parisi.SpectralMoments.Proofs

private theorem sign_sq_one (b : Bool) : Parisi.sign b ^ 2 = 1 := by
  cases b <;> simp [Parisi.sign]

private theorem smOverlap_sq {d : Parisi.Dim} {L : Parisi.Side}
    (t : Parisi.SmPair d L) (x : Parisi.Torus d L) :
    Parisi.smOverlap t x ^ 2 = 1 := by
  unfold Parisi.smOverlap
  rw [mul_pow, sign_sq_one, sign_sq_one, one_mul]

private theorem mean_one_torus (d : Parisi.Dim) (L : Parisi.Side) :
    Parisi.mean (fun _ : Parisi.Torus d L => (1 : ℝ)) = 1 := by
  have : Nonempty (Parisi.Torus d L) := ⟨0⟩
  unfold Parisi.mean
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

public theorem SmSpinMass : Parisi.SmSpinMassStatement := by
  unfold Parisi.SmSpinMassStatement
  intro d L hs t
  have hsq : (fun x => Parisi.smOverlap t x ^ 2) =
      (fun _ : Parisi.Torus d L => (1 : ℝ)) := funext (smOverlap_sq t)
  rw [hs.2.1 (Parisi.smOverlap t)]
  exact (congrArg Parisi.mean hsq).trans (mean_one_torus d L)

end Parisi.SpectralMoments.Proofs
