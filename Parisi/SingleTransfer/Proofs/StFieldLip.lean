module
public import Parisi.SingleTransfer.Statements.Variance

noncomputable section

namespace Parisi.SingleTransfer.Proofs

private abbrev fieldCoef (d : Parisi.Dim) (L : Parisi.Side) : Parisi.Spatial.Inputs d L → ℝ :=
  Sum.elim (fun _ => (0 : ℝ)) (fun _ => Real.sqrt (Parisi.Spatial.delta d))

private lemma fieldCoef_sq_sum (d : Parisi.Dim) (L : Parisi.Side) (hδ : 0 ≤ Parisi.Spatial.delta d) :
    ∑ j : Parisi.Spatial.Inputs d L, fieldCoef d L j ^ 2 =
      (Fintype.card (Parisi.Torus d L) : ℝ) *
        ((Parisi.Spatial.depth d : ℝ) * Parisi.Spatial.delta d) := by
  rw [Fintype.sum_sum_type]
  simp only [fieldCoef, Sum.elim_inl, Sum.elim_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, zero_add, Real.sq_sqrt hδ, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma plusEval_field_eq (d : Parisi.Dim) (L : Parisi.Side)
    (z : Parisi.Spatial.Inputs d L → ℝ) :
    Parisi.ST.plusEval (Parisi.ST.field d L) z = ∑ j, fieldCoef d L j * z j := by
  have hpath : ∀ x : Parisi.Torus d L,
      Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) (Parisi.Spatial.depth d) x =
        Real.sqrt (Parisi.Spatial.delta d) *
          ∑ i : Fin (Parisi.Spatial.depth d), z (Sum.inr (i, x)) := by
    intro x
    unfold Parisi.Spatial.pathAt Parisi.Spatial.pathPart
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  have hlhs : Parisi.ST.plusEval (Parisi.ST.field d L) z =
      ∑ x : Parisi.Torus d L,
        Real.sqrt (Parisi.Spatial.delta d) * ∑ i : Fin (Parisi.Spatial.depth d), z (Sum.inr (i, x)) := by
    unfold Parisi.ST.plusEval Parisi.ST.field Parisi.Spatial.twist
    refine Finset.sum_congr rfl fun x _ => ?_
    have hs : Parisi.sign (Parisi.Local.allPlus (Parisi.Torus d L) x) = 1 := by
      simp [Parisi.sign, Parisi.Local.allPlus]
    show 1 * Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) (Parisi.Spatial.depth d) x *
        Parisi.sign (Parisi.Local.allPlus (Parisi.Torus d L) x) =
      Real.sqrt (Parisi.Spatial.delta d) * ∑ i : Fin (Parisi.Spatial.depth d), z (Sum.inr (i, x))
    rw [hs, hpath x, one_mul, mul_one]
  rw [hlhs, Fintype.sum_sum_type]
  simp only [fieldCoef, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]

public theorem StFieldLip : Parisi.StFieldLipStatement := by
  intro p d L hA
  unfold Parisi.Spatial.auxFacts at hA
  obtain ⟨-, hδ, -, hdk, -⟩ := hA
  have hδ0 : 0 ≤ Parisi.Spatial.delta d := hδ.le
  have hN : (0 : ℝ) ≤ Parisi.ST.nSites d L := by
    unfold Parisi.ST.nSites
    positivity
  have hκ : 0 ≤ Parisi.ST.nSites d L * Parisi.Spatial.kappa d := by
    refine mul_nonneg hN ?_
    have h0 : (0 : ℝ) ≤ (Parisi.Spatial.depth d : ℝ) * Parisi.Spatial.delta d :=
      mul_nonneg (by positivity) hδ0
    exact le_trans h0 hdk.le
  unfold Parisi.Local.lip
  intro x y
  rw [Real.sq_sqrt hκ, plusEval_field_eq, plusEval_field_eq, ← Finset.sum_sub_distrib]
  have hdiff : ∑ j, (fieldCoef d L j * x j - fieldCoef d L j * y j) =
      ∑ j, fieldCoef d L j * (x j - y j) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fieldCoef d L) (fun j => x j - y j)
  have hsq : ∑ j, (x j - y j) ^ 2 = Parisi.Local.sqNorm (x - y) := rfl
  have hc : ∑ j, fieldCoef d L j ^ 2 ≤ Parisi.ST.nSites d L * Parisi.Spatial.kappa d := by
    rw [fieldCoef_sq_sum d L hδ0]
    unfold Parisi.ST.nSites
    exact mul_le_mul_of_nonneg_left hdk.le (by positivity)
  have hnonneg : 0 ≤ Parisi.Local.sqNorm (x - y) :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [← hsq] at hnonneg ⊢
  calc (∑ j, fieldCoef d L j * (x j - y j)) ^ 2
      ≤ (∑ j, fieldCoef d L j ^ 2) * ∑ j, (x j - y j) ^ 2 := cs
    _ ≤ (Parisi.ST.nSites d L * Parisi.Spatial.kappa d) * ∑ j, (x j - y j) ^ 2 :=
        mul_le_mul_of_nonneg_right hc hnonneg

end Parisi.SingleTransfer.Proofs

end
