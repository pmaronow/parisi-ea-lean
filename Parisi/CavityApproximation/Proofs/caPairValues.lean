module
public import Parisi.CavityApproximation.Statements.Square

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory Parisi

private lemma continuous_caU' (h : ℝ) : Continuous (caU h) := by
  unfold caU
  exact (Real.continuous_cosh.comp (continuous_const.add continuous_id)).div_const _

private lemma measurable_caPick' {n m : ℕ} (r : Fin n → Fin m) : Measurable (caPick r) :=
  measurable_pi_iff.mpr (fun a => measurable_pi_apply (r a))

private lemma measurable_caProd' (h : ℝ) (a b : Fin 2) :
    Measurable (fun z : CaVec 2 => caU h (z a) * caU h (z b)) :=
  ((continuous_caU' h).measurable.comp (measurable_pi_apply a)).mul
    ((continuous_caU' h).measurable.comp (measurable_pi_apply b))

private lemma integral_transfer' {m : ℕ} (μ : Measure (CaVec m)) (ν : Measure (CaVec 2))
    (i j : Fin m) (hν : μ.map (caPick (caPair i j)) = ν)
    (g : CaVec 2 → ℝ) (hg : Measurable g) :
    ∫ y, g (caPick (caPair i j) y) ∂μ = ∫ z, g z ∂ν := by
  subst hν
  exact (integral_map (measurable_caPick' _).aemeasurable hg.aestronglyMeasurable).symm

private lemma caProduct_pair' {m : ℕ} (h : ℝ) (i j : Fin m) (y : CaVec m) :
    caProduct h 0 1 (caPick (caPair i j) y) = caProduct h i j y := by
  simp [caProduct, caPick, caPair]

private lemma caProduct_diag' {m : ℕ} (h : ℝ) (i k : Fin m) (y : CaVec m) :
    caProduct h 0 0 (caPick (caPair i k) y) = caProduct h i i y := by
  simp [caProduct, caPick, caPair]

private lemma caB_eq_integral_pair' {m : ℕ} (μ : Measure (CaVec m)) (ν : Measure (CaVec 2))
    (h : ℝ) (i j : Fin m) (hν : μ.map (caPick (caPair i j)) = ν) :
    ∫ y, caProduct h i j y ∂μ = caB ν h := by
  have e : ∫ y, caProduct h i j y ∂μ = ∫ y, caProduct h 0 1 (caPick (caPair i j) y) ∂μ := by
    simp only [caProduct_pair']
  rw [e]
  exact integral_transfer' μ ν i j hν (caProduct h 0 1) (measurable_caProd' h 0 1)

private lemma caA_eq_integral_diag' {m : ℕ} (μ : Measure (CaVec m)) (ν : Measure (CaVec 2))
    (h : ℝ) (i k : Fin m) (hν : μ.map (caPick (caPair i k)) = ν) :
    ∫ y, caProduct h i i y ∂μ = caA ν h := by
  have e : ∫ y, caProduct h i i y ∂μ = ∫ y, caProduct h 0 0 (caPick (caPair i k) y) ∂μ := by
    simp only [caProduct_diag']
  rw [e]
  exact integral_transfer' μ ν i k hν (caProduct h 0 0) (measurable_caProd' h 0 0)

private lemma caA_le' (ν : Measure (CaVec 2)) (h K : ℝ) (hν : caCoord ν h K) :
    caA ν h ≤ K := by
  have hsq := (hν 0).2.2.1.2
  have e : caA ν h = ∫ y, (caU h (y 0)) ^ 2 ∂ν := by
    unfold caA caProduct
    simp only [sq]
  rw [e]
  exact hsq

private lemma caB_nonneg' (ν : Measure (CaVec 2)) (h K : ℝ) (hν : caCoord ν h K) :
    0 ≤ caB ν h := by
  have hpos : ∀ y : CaVec 2, 0 < caU h (y 0) * caU h (y 1) := fun y =>
    mul_pos ((hν 0).2.1 y) ((hν 1).2.1 y)
  unfold caB caProduct
  exact integral_nonneg fun y => (hpos y).le

public theorem caPairValues : Parisi.caPairValuesStatement := by
  intro hProd m hm μ ν h K hμ hνC hpair
  have hint : ∀ i j : Fin m, Integrable (caProduct h i j) μ :=
    fun i j => hProd m μ h K hμ i j
  refine ⟨?_, caA_le' ν h K hνC, caB_nonneg' ν h K hνC⟩
  intro i j
  refine ⟨hint i j, ?_⟩
  by_cases hij : i = j
  · subst hij
    have hcard : 1 < Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      exact hm
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card hcard i
    rw [caA_eq_integral_diag' μ ν h i k (hpair i k hk.symm)]
    simp only [caCell, ↓reduceIte]
    ring
  · rw [caB_eq_integral_pair' μ ν h i j (hpair i j hij)]
    have hval : i.val ≠ j.val := fun e => hij (Fin.ext e)
    simp only [caCell, hval, ↓reduceIte, add_zero]

end Parisi.CavityApproximation.Proofs
