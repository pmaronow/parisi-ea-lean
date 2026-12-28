module
public import Parisi.SpectralMoments.Statements.Angular

namespace Parisi.SpectralMoments.Proofs

private lemma sum_bool_prod_conj {d : Parisi.Dim} (z : Parisi.Axis d → ℂ) :
    ∑ b : Parisi.Axis d → Bool, ∏ j, (if b j then starRingEnd ℂ (z j) else z j)
      = ((∏ j, 2 * (z j).re : ℝ) : ℂ) := by
  have h1 : ∑ b : Parisi.Axis d → Bool, ∏ j, (if b j then starRingEnd ℂ (z j) else z j)
      = ∏ j, ∑ x : Bool, (if x then starRingEnd ℂ (z j) else z j) :=
    (Fintype.prod_sum (fun (j : Parisi.Axis d) (x : Bool) =>
      if x then starRingEnd ℂ (z j) else z j)).symm
  have h2 : ∀ j : Parisi.Axis d, ∑ x : Bool, (if x then starRingEnd ℂ (z j) else z j)
      = ((2 * (z j).re : ℝ) : ℂ) := by
    intro j
    rw [Fintype.sum_bool]
    show starRingEnd ℂ (z j) + z j = _
    rw [add_comm]
    exact Complex.add_conj (z j)
  rw [h1, Finset.prod_congr rfl (fun j _ => h2 j), Complex.ofReal_prod]

private lemma sum_re_prod {d : Parisi.Dim} (z : Parisi.Axis d → ℂ) :
    ∑ b : Parisi.Axis d → Bool, (∏ j, (if b j then starRingEnd ℂ (z j) else z j)).re
      = (2 : ℝ) ^ Fintype.card (Parisi.Axis d) * ∏ j, (z j).re := by
  have h := congrArg Complex.re (sum_bool_prod_conj z)
  rw [Complex.re_sum] at h
  rw [h, Complex.ofReal_re, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

private lemma sum_two_mul_one_sub {ι : Type} [Fintype ι] (r : ι → ℝ) :
    ∑ b, 2 * (1 - r b) = 2 * (Fintype.card ι : ℝ) - 2 * ∑ b, r b := by
  have h : ∀ b, 2 * (1 - r b) = 2 - 2 * r b := fun b => by ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

public theorem SmBoolProduct : Parisi.SmBoolProductStatement := by
  intro d z
  have hcard : (Fintype.card (Parisi.Axis d → Bool) : ℝ)
      = (2 : ℝ) ^ Fintype.card (Parisi.Axis d) := by
    simp [Fintype.card_bool]
  have hpos : (2 : ℝ) ^ Fintype.card (Parisi.Axis d) ≠ 0 := by positivity
  simp only [Parisi.mean]
  rw [sum_two_mul_one_sub, hcard, sum_re_prod z, div_eq_iff hpos]
  ring

end Parisi.SpectralMoments.Proofs
