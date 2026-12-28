module
public import Parisi.Sensitivity.Statements.Row

namespace Parisi.Sensitivity.Proofs

private lemma card_pos_real (V : Type) [Fintype V] [Nonempty V] :
    (0 : ℝ) < (Fintype.card V : ℝ) := by
  exact_mod_cast Fintype.card_pos

private lemma sq_le_one_of_unit {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 2 ≤ 1 := by
  nlinarith

private lemma sum_sq_le_card (V : Type) [Fintype V] (q : V → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    ∑ i, q i ^ 2 ≤ (Fintype.card V : ℝ) := by
  calc ∑ i, q i ^ 2 ≤ ∑ _i : V, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => sq_le_one_of_unit (hq i).1 (hq i).2
    _ = (Fintype.card V : ℝ) := by simp

private lemma sq_sum_le (V : Type) [Fintype V] (d q : V → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    (∑ i, d i * q i) ^ 2 ≤ (∑ i, d i ^ 2) * (Fintype.card V : ℝ) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d q
  have hT : 0 ≤ ∑ i, d i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (d i)
  calc (∑ i, d i * q i) ^ 2 ≤ (∑ i, d i ^ 2) * (∑ i, q i ^ 2) := cs
    _ ≤ (∑ i, d i ^ 2) * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_sq_le_card V q hq) hT

private lemma mean_diff (V : Type) [Fintype V] (K : Parisi.Profile V) (q : V → ℝ) :
    Parisi.mean q - Parisi.mean (fun i => Parisi.Local.row K i * q i) =
      (∑ i, (1 - Parisi.Local.row K i) * q i) / (Fintype.card V : ℝ) := by
  have hs : ∑ i, (1 - Parisi.Local.row K i) * q i =
      ∑ i, q i - ∑ i, Parisi.Local.row K i * q i := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  unfold Parisi.mean
  rw [hs, sub_div]

private lemma defect_eq (V : Type) [Fintype V] (K : Parisi.Profile V) :
    Parisi.Local.defect K =
      (∑ i, (1 - Parisi.Local.row K i) ^ 2) / (Fintype.card V : ℝ) := by
  have hsq : ∀ i, (Parisi.Local.row K i - 1) ^ 2 = (1 - Parisi.Local.row K i) ^ 2 :=
    fun i => by ring
  simp only [Parisi.Local.defect, Parisi.mean, hsq]

public theorem SensDeviation : Parisi.SensDeviationStatement := by
  intro V _ _ K q hq
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) := card_pos_real V
  rw [mean_diff V K q, defect_eq V K]
  apply Real.abs_le_sqrt
  rw [div_pow, div_le_div_iff₀ (pow_pos hN 2) hN]
  have h1 : (∑ i, (1 - Parisi.Local.row K i) * q i) ^ 2 ≤
      (∑ i, (1 - Parisi.Local.row K i) ^ 2) * (Fintype.card V : ℝ) :=
    sq_sum_le V (fun i => 1 - Parisi.Local.row K i) q hq
  have h2 := mul_le_mul_of_nonneg_right h1 hN.le
  nlinarith [h2]

end Parisi.Sensitivity.Proofs
