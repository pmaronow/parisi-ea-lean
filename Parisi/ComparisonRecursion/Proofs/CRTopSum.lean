module
public import Parisi.ComparisonRecursion.Statements.Path

namespace Parisi.ComparisonRecursion.Proofs

private theorem crTopSum_first_mul {d : Parisi.Dim} {L : Parisi.Side} {n : ℕ}
    {F : Parisi.Spatial.Test d L} (a : ℝ) (hF : Parisi.Spatial.First n F) :
    Parisi.Spatial.First n (fun σ => a * F σ) := by
  intro σ τ h
  show a * F σ = a * F τ
  rw [hF σ τ h]

private theorem crTopSum_first_sum {ι : Type} {d : Parisi.Dim} {L : Parisi.Side}
    (P : Finset ι) (G : ι → Parisi.Spatial.Test d L) (k : ℕ)
    (h : ∀ j ∈ P, Parisi.Spatial.First k (G j)) :
    Parisi.Spatial.First k (fun σ => ∑ j ∈ P, G j σ) := by
  intro σ τ hστ
  show (∑ j ∈ P, G j σ) = ∑ j ∈ P, G j τ
  exact Finset.sum_congr rfl (fun j hj => h j hj σ τ hστ)

public theorem CRTopSum : Parisi.CRTopSumStatement := by
  unfold Parisi.CRTopSumStatement
  intro d L E hE b s m k F U Y hF hU hY hcard hpow hbound

  have hS : Parisi.Spatial.First k
      (fun σ => ∑ z ∈ Parisi.crPairs k, Parisi.crPower b s m z σ) :=
    crTopSum_first_sum (Parisi.crPairs k) (Parisi.crPower b s m) k
      (fun z hz => (hpow z hz).1)

  have hES : E (fun σ => ∑ z ∈ Parisi.crPairs k, Parisi.crPower b s m z σ)
      = ∑ z ∈ Parisi.crPairs k, E (Parisi.crPower b s m z) :=
    hE.sum (ℕ × ℕ) (Parisi.crPairs k) k (Parisi.crPower b s m)
      (fun z hz => (hpow z hz).1)

  have hG : Parisi.Spatial.First k
      (fun σ => U * ∑ z ∈ Parisi.crPairs k, Parisi.crPower b s m z σ) :=
    crTopSum_first_mul U hS
  have hScale : E (fun σ => U * ∑ z ∈ Parisi.crPairs k, Parisi.crPower b s m z σ)
      = U * E (fun σ => ∑ z ∈ Parisi.crPairs k, Parisi.crPower b s m z σ) :=
    hE.scale k U _ hS

  have hDom : |E F| ≤ E (fun σ => U * ∑ z ∈ Parisi.crPairs k, Parisi.crPower b s m z σ) :=
    hE.dom k F _ hF hG hbound

  have hSumLe : ∑ z ∈ Parisi.crPairs k, E (Parisi.crPower b s m z)
      ≤ ∑ z ∈ Parisi.crPairs k, U ^ 4 * Y :=
    Finset.sum_le_sum (fun z hz => (hpow z hz).2)

  have hConst : ∑ z ∈ Parisi.crPairs k, U ^ 4 * Y
      = ((Parisi.crPairs k).card : ℝ) * (U ^ 4 * Y) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hK : 0 ≤ U ^ 4 * Y := mul_nonneg (pow_nonneg hU 4) hY
  have hCountLe : ((Parisi.crPairs k).card : ℝ) * (U ^ 4 * Y) ≤ U * (U ^ 4 * Y) :=
    mul_le_mul_of_nonneg_right hcard hK
  calc |E F|
      ≤ E (fun σ => U * ∑ z ∈ Parisi.crPairs k, Parisi.crPower b s m z σ) := hDom
    _ = U * E (fun σ => ∑ z ∈ Parisi.crPairs k, Parisi.crPower b s m z σ) := hScale
    _ = U * ∑ z ∈ Parisi.crPairs k, E (Parisi.crPower b s m z) := by rw [hES]
    _ ≤ U * ∑ z ∈ Parisi.crPairs k, U ^ 4 * Y :=
        mul_le_mul_of_nonneg_left hSumLe hU
    _ = U * (((Parisi.crPairs k).card : ℝ) * (U ^ 4 * Y)) := by rw [hConst]
    _ ≤ U * (U * (U ^ 4 * Y)) := mul_le_mul_of_nonneg_left hCountLe hU
    _ = U ^ 6 * Y := by ring

end Parisi.ComparisonRecursion.Proofs
