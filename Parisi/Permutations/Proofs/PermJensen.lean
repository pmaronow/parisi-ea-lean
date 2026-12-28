module
public import Parisi.Permutations.Statements.Average

namespace Parisi.Permutations.Proofs

public theorem PermJensen : Parisi.PermJensenStatement := by
  intro I J _ _ F s r hF hs hr
  have hpos : (0 : ℝ) < (Fintype.card I : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hw : ∑ _i ∈ (Finset.univ : Finset I), (Fintype.card I : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_inv_cancel₀ hpos.ne'
  have hw0 : ∀ _i ∈ (Finset.univ : Finset I), (0 : ℝ) ≤ (Fintype.card I : ℝ)⁻¹ :=
    fun _ _ => inv_nonneg.mpr hpos.le
  have hmem : ∀ i ∈ (Finset.univ : Finset I), s i ∈ {a : J → ℝ | ∀ j, 0 ≤ a j} :=
    fun i _ j => hs i j
  have key := hF.le_map_sum (t := Finset.univ) (w := fun _ => (Fintype.card I : ℝ)⁻¹)
    (p := s) hw0 hw hmem
  have lhs : ∑ i ∈ (Finset.univ : Finset I), (Fintype.card I : ℝ)⁻¹ • F (s i) = r := by
    simp only [hr, smul_eq_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [lhs] at key
  exact key

end Parisi.Permutations.Proofs
