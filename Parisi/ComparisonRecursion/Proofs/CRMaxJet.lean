module
public import Parisi.ComparisonRecursion.Statements.Path

namespace Parisi.ComparisonRecursion.Proofs

private theorem crM_nonneg_aux (p : Parisi.Parameters) (n m : ℕ) :
    0 ≤ Parisi.crM p n m := by
  unfold Parisi.crM
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [p.ht])) (sq_nonneg _)

private theorem crJet_bound_aux (hW : Parisi.CRWordsStatement)
    (hS : Parisi.CRMaxScoreStatement)
    (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side)
    (b s : Parisi.Torus d L) (F : Parisi.Spatial.Test d L) (n m : ℕ)
    (hF : Parisi.Spatial.UnitTest F) (σ : Parisi.Spatial.Config d L) (Z : ℝ)
    (hZ : 0 ≤ Z)
    (hrow : ∀ z ∈ Parisi.crPairs (n+4*m), |Parisi.Spatial.row s z.2 z.1 σ b| ≤ Z) :
    ∀ j : ℕ, j ≤ 2*m → |Parisi.crJet p n b s F j σ| ≤ Parisi.crM p n m ^ j * Z ^ j := by
  intro j
  induction j with
  | zero =>
    intro _
    show |F σ| ≤ Parisi.crM p n m ^ 0 * Z ^ 0
    rw [pow_zero, pow_zero, mul_one]
    exact hF σ
  | succ j ih =>
    intro hj
    have hj' : j ≤ 2*m := by omega
    have ih' := ih hj'
    have hk : n + 2*j + 2 ≤ n + 4*m := by omega
    have hscore : |p.t * Parisi.Spatial.score (n+2*j) b s σ| ≤ Parisi.crM p n m * Z :=
      hS hW p d L b s n m (n+2*j) σ Z hk hZ hrow
    have hA : 0 ≤ Parisi.crM p n m * Z := mul_nonneg (crM_nonneg_aux p n m) hZ
    have hX : 0 ≤ Parisi.crM p n m ^ j * Z ^ j := by
      exact mul_nonneg (pow_nonneg (crM_nonneg_aux p n m) j) (pow_nonneg hZ j)
    show |p.t * (Parisi.crJet p n b s F j σ * Parisi.Spatial.score (n+2*j) b s σ)|
      ≤ Parisi.crM p n m ^ (j+1) * Z ^ (j+1)
    have hrearr : p.t * (Parisi.crJet p n b s F j σ * Parisi.Spatial.score (n+2*j) b s σ)
        = (p.t * Parisi.Spatial.score (n+2*j) b s σ) * Parisi.crJet p n b s F j σ := by
      ring
    rw [hrearr, abs_mul]
    calc |p.t * Parisi.Spatial.score (n+2*j) b s σ| * |Parisi.crJet p n b s F j σ|
        ≤ (Parisi.crM p n m * Z) * (Parisi.crM p n m ^ j * Z ^ j) :=
          mul_le_mul hscore ih' (abs_nonneg _) hA
      _ = Parisi.crM p n m ^ (j+1) * Z ^ (j+1) := by ring

public theorem CRMaxJet : Parisi.CRMaxJetStatement := by
  intro hW hS p d L b s F n m hF σ Z hZ hrow j hj
  exact crJet_bound_aux hW hS p d L b s F n m hF σ Z hZ hrow j hj

end Parisi.ComparisonRecursion.Proofs
