module
public import Parisi.ComparisonRecursion.Statements.Path

namespace Parisi.ComparisonRecursion.Proofs

private lemma mem_crPairs_one_zero (k : ℕ) (hk : 2 ≤ k) :
    ((1 : ℕ), (0 : ℕ)) ∈ Parisi.crPairs k := by
  unfold Parisi.crPairs
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
      by norm_num⟩

public theorem CRDominate : Parisi.CRDominateStatement := by
  intro hW hS hJ p d L b s F n m U hm hF hU σ
  have hne : (Parisi.crPairs (n + 4 * m)).Nonempty :=
    ⟨(1, 0), mem_crPairs_one_zero _ (by omega)⟩
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (Parisi.crPairs (n + 4 * m))
    (fun w : ℕ × ℕ => |Parisi.Spatial.row s w.2 w.1 σ b|) hne
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = |Parisi.Spatial.row s z.2 z.1 σ b| := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    exact abs_nonneg _
  have hbound : ∀ w ∈ Parisi.crPairs (n + 4 * m), |Parisi.Spatial.row s w.2 w.1 σ b| ≤ Z := by
    intro w hw
    rw [hZ]
    exact hmax w hw
  have hjet := hJ hW hS p d L b s F n m hF σ Z hZ0 hbound (2 * m) le_rfl
  have hpow : Parisi.crPower b s m z σ = Z ^ (2 * m) := by
    rw [hZ]
    rfl
  have hle : Parisi.crPower b s m z σ ≤
      ∑ w ∈ Parisi.crPairs (n + 4 * m), Parisi.crPower b s m w σ :=
    Finset.single_le_sum (f := fun w : ℕ × ℕ => Parisi.crPower b s m w σ)
      (fun w _ => by
        unfold Parisi.crPower
        exact pow_nonneg (abs_nonneg _) _) hz
  have hU0 : 0 ≤ U := le_trans (Even.pow_nonneg (even_two_mul m) _) hU
  have hZn : 0 ≤ Z ^ (2 * m) := pow_nonneg hZ0 _
  calc |Parisi.crJet p n b s F (2 * m) σ|
      ≤ Parisi.crM p n m ^ (2 * m) * Z ^ (2 * m) := hjet
    _ ≤ U * Z ^ (2 * m) := mul_le_mul_of_nonneg_right hU hZn
    _ ≤ U * ∑ w ∈ Parisi.crPairs (n + 4 * m), Parisi.crPower b s m w σ := by
        apply mul_le_mul_of_nonneg_left _ hU0
        rw [← hpow]
        exact hle

end Parisi.ComparisonRecursion.Proofs
