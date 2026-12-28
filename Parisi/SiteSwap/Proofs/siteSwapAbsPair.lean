module
public import Parisi.SiteSwap.Statements.Score

namespace Parisi.SiteSwap.Proofs

private lemma abs_sign_bool (b : Bool) : |Parisi.sign b| = 1 := by
  cases b <;> simp [Parisi.sign]

private lemma abs_u_one {d : Dim} {L : Side} (σ : Parisi.Spatial.Config d L)
    (a b : ℕ) (x : Parisi.Torus d L) : |Parisi.u σ a b x| = 1 := by
  unfold Parisi.u
  rw [abs_mul, abs_sign_bool, abs_sign_bool, one_mul]

private lemma abs_phiDiff_le {d : Dim} {L : Side} (x s : Parisi.Torus d L)
    (σ : Parisi.Spatial.Config d L) (a b : ℕ) :
    |Parisi.Spatial.phiDiff s a b σ x| ≤ 2 := by
  unfold Parisi.Spatial.phiDiff Parisi.Spatial.diff
  have h1 := abs_u_one σ a b x
  have h2 := abs_u_one σ a b (x + s)
  have h3 := abs_add_le (Parisi.u σ a b x) (-Parisi.u σ a b (x + s))
  rw [abs_neg] at h3
  rw [sub_eq_add_neg]
  linarith

public theorem siteSwapAbsPair : Parisi.siteSwapAbsPairStatement := by
  unfold Parisi.siteSwapAbsPairStatement
  intro d L x s σ a b
  unfold Parisi.Spatial.pairScore Parisi.siteSwapAbsRow
  rw [abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_phiDiff_le x s σ a b) (abs_nonneg _)

end Parisi.SiteSwap.Proofs
