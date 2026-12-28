module
public import Parisi.ComparisonRecursion.Statements.Path

namespace Parisi.ComparisonRecursion.Proofs

private theorem crPairs_mono {k k' : ℕ} (h : k ≤ k') :
    Parisi.crPairs k ⊆ Parisi.crPairs k' := by
  intro z hz
  unfold Parisi.crPairs at hz ⊢
  obtain ⟨hz1, h3⟩ := Finset.mem_filter.mp hz
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz1
  have h1 := Finset.mem_range.mp ha
  have h2 := Finset.mem_range.mp hb
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, h3⟩

private theorem abs_sign_le (s : Bool) : |Parisi.sign s| ≤ 1 := by
  cases s <;> simp [Parisi.sign]

private theorem abs_u_le {V : Type} (σ : ℕ → Parisi.Spin V) (i j : ℕ) (x : V) :
    |Parisi.u σ i j x| ≤ 1 := by
  unfold Parisi.u
  rw [abs_mul]
  have hi := abs_sign_le (σ i x)
  have hj := abs_sign_le (σ j x)
  have hj0 : 0 ≤ |Parisi.sign (σ j x)| := abs_nonneg _
  calc |Parisi.sign (σ i x)| * |Parisi.sign (σ j x)|
      ≤ 1 * 1 := mul_le_mul hi hj hj0 (by norm_num)
    _ = 1 := by norm_num

private theorem phiDiff_abs_le {d : Parisi.Dim} {L : Parisi.Side}
    (s : Parisi.Torus d L) (a b : ℕ) (σ : Parisi.Spatial.Config d L)
    (x : Parisi.Torus d L) :
    |Parisi.Spatial.phiDiff s a b σ x| ≤ 2 := by
  have h1 := abs_u_le σ a b x
  have h2 := abs_u_le σ a b (x + s)
  change |Parisi.u σ a b x - Parisi.u σ a b (x + s)| ≤ 2
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem crM_nonneg (p : Parisi.Parameters) (n m : ℕ) : 0 ≤ Parisi.crM p n m := by
  unfold Parisi.crM
  have h1 : 0 ≤ 1 + p.t := by linarith [p.ht]
  exact mul_nonneg (mul_nonneg (by norm_num) h1) (sq_nonneg _)

public theorem CRMaxScore : Parisi.CRMaxScoreStatement := by
  unfold Parisi.CRMaxScoreStatement
  intro hw p d L b s n m k σ Z hk hZ hrow
  have hW : Parisi.CRWords := hw
  have hsub : Parisi.crPairs (k+2) ⊆ Parisi.crPairs (n+4*m) := crPairs_mono hk
  have hid := hW.scoreId hW.pairs p d L k b s σ
  have hcoef := hW.coeff hW.pairs p n m k (by omega)
  have hM := crM_nonneg p n m
  have hbound : ∀ z ∈ Parisi.crPairs (k+2),
      |Parisi.crCoeff p k z * (Parisi.Spatial.phiDiff s z.2 z.1 σ b
        * Parisi.Spatial.row s z.2 z.1 σ b)| ≤ |Parisi.crCoeff p k z| * (2 * Z) := by
    intro z hz
    have hr := hrow z (hsub hz)
    have hf := phiDiff_abs_le s z.2 z.1 σ b
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hf hr (abs_nonneg _) (by norm_num)) (abs_nonneg _)
  have hsum : |p.t * Parisi.Spatial.score k b s σ| ≤
      (∑ z ∈ Parisi.crPairs (k+2), |Parisi.crCoeff p k z|) * (2 * Z) := by
    rw [hid]
    calc |∑ z ∈ Parisi.crPairs (k+2), Parisi.crCoeff p k z * (Parisi.Spatial.phiDiff s z.2 z.1 σ b
            * Parisi.Spatial.row s z.2 z.1 σ b)|
        ≤ ∑ z ∈ Parisi.crPairs (k+2), |Parisi.crCoeff p k z * (Parisi.Spatial.phiDiff s z.2 z.1 σ b
            * Parisi.Spatial.row s z.2 z.1 σ b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ Parisi.crPairs (k+2), |Parisi.crCoeff p k z| * (2 * Z) := Finset.sum_le_sum hbound
      _ = (∑ z ∈ Parisi.crPairs (k+2), |Parisi.crCoeff p k z|) * (2 * Z) := by
          rw [Finset.sum_mul]
  have hcoef' : (∑ z ∈ Parisi.crPairs (k+2), |Parisi.crCoeff p k z|) * (2 * Z) ≤
      (Parisi.crM p n m / 8) * (2 * Z) :=
    mul_le_mul_of_nonneg_right hcoef (by linarith)
  have hfin : (Parisi.crM p n m / 8) * (2 * Z) ≤ Parisi.crM p n m * Z := by
    nlinarith [mul_nonneg hM hZ]
  exact hsum.trans (hcoef'.trans hfin)

end Parisi.ComparisonRecursion.Proofs
