module
public import Parisi.PinSeries.Statements.Derivatives

namespace Parisi.PinSeries.Proofs

private theorem abs_sign_eq_one (b : Bool) : |Parisi.sign b| = 1 := by
  cases b <;> simp [Parisi.sign]

private theorem abs_u_le_one {d : Parisi.Dim} {L : Parisi.Side}
    (σ : ℕ → Parisi.Spin (Parisi.Torus d L)) (a b : ℕ) (x : Parisi.Torus d L) :
    |Parisi.u σ a b x| ≤ 1 := by
  unfold Parisi.u
  rw [abs_mul, abs_sign_eq_one, abs_sign_eq_one]
  norm_num

private theorem abs_phiDiff_le_two {d : Parisi.Dim} {L : Parisi.Side}
    (σ : ℕ → Parisi.Spin (Parisi.Torus d L)) (a b : ℕ) (s x : Parisi.Torus d L) :
    |Parisi.Spatial.phiDiff s a b σ x| ≤ 2 := by
  have h1 := abs_u_le_one σ a b x
  have h2 := abs_u_le_one σ a b (x + s)
  have e : Parisi.Spatial.phiDiff s a b σ x =
      Parisi.u σ a b x + -Parisi.u σ a b (x + s) := by
    simp only [Parisi.Spatial.phiDiff, Parisi.Spatial.diff, sub_eq_add_neg]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith

private theorem torusDist_shift {d : Parisi.Dim} {L : Parisi.Side}
    (x s : Parisi.Torus d L) :
    Parisi.torusDist x (x + s) = Parisi.torusDist 0 s := by
  unfold Parisi.torusDist
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.zero_apply, zero_sub, sub_zero]
  rw [show x i - (x i + s i) = -s i by ring, show x i + s i - x i = s i by ring]

private theorem torusK_shift {d : Parisi.Dim} {L : Parisi.Side}
    (x s : Parisi.Torus d L) :
    Parisi.torusK d L x (x + s) = Parisi.torusK d L 0 s := by
  unfold Parisi.torusK
  rw [torusDist_shift]

private theorem abs_combo_le_two (A B κ p q : ℝ)
    (h1a : -1 ≤ A - κ * q) (h1b : A - κ * q ≤ 1)
    (h2a : -1 ≤ B - κ * p) (h2b : B - κ * p ≤ 1) :
    |A - B + κ * (p - q)| ≤ 2 := by
  have e : A - B + κ * (p - q) = (A - κ * q) - (B - κ * p) := by ring
  rw [e, abs_le]
  constructor <;> linarith

private theorem abs_row_le_two {d : Parisi.Dim} {L : Parisi.Side}
    (hErase : Parisi.PsDEraseStatement)
    (hK : Parisi.ValidProfile (Parisi.torusK d L))
    (hsum : ∀ z, (∑ w, Parisi.torusK d L z w) = 1)
    (s x : Parisi.Torus d L) (σ : ℕ → Parisi.Spin (Parisi.Torus d L)) (a b : ℕ) :
    |Parisi.Spatial.row s a b σ x| ≤ 2 := by
  have hv : ∀ z, |Parisi.u σ a b z| ≤ 1 := fun z => abs_u_le_one σ a b z
  have e1 := hErase d L (Parisi.torusK d L) (Parisi.u σ a b) x (x + s)
    (hK.2.1 x) (hsum x) hv
  have e2 := hErase d L (Parisi.torusK d L) (Parisi.u σ a b) (x + s) x
    (hK.2.1 (x + s)) (hsum (x + s)) hv
  have hk1 := torusK_shift x s
  have hk2 : Parisi.torusK d L (x + s) x = Parisi.torusK d L 0 s := by
    rw [hK.1 (x + s) x]
    exact hk1
  rw [hk1] at e1
  rw [hk2] at e2
  obtain ⟨h1a, h1b⟩ := abs_le.mp e1
  obtain ⟨h2a, h2b⟩ := abs_le.mp e2
  simp only [Parisi.Spatial.row, Parisi.Spatial.raw, Parisi.Spatial.phiDiff,
    Parisi.Spatial.diff]
  exact abs_combo_le_two _ _ _ _ _ h1a h1b h2a h2b

public theorem PsDPair : Parisi.PsDPairStatement := by
  unfold Parisi.PsDPairStatement
  intro hErase d L hK hsum x s σ a b
  unfold Parisi.Spatial.pairScore
  rw [abs_neg, abs_mul]
  have hp := abs_phiDiff_le_two σ a b s x
  have hr := abs_row_le_two hErase hK hsum s x σ a b
  calc |Parisi.Spatial.phiDiff s a b σ x| * |Parisi.Spatial.row s a b σ x|
      ≤ 2 * 2 := mul_le_mul hp hr (abs_nonneg _) (by norm_num)
    _ = 4 := by norm_num

end Parisi.PinSeries.Proofs
