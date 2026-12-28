module
public import Parisi.ColumnSwap.Statements.Reduction

namespace Parisi.ColumnSwap.Proofs

open Parisi

private lemma weighted_cs {ι : Type} [Fintype ι] (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (f i * g i)) ^ 2 ≤ (∑ i, w i * f i ^ 2) * (∑ i, w i * g i ^ 2) := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))

private lemma final_cs (R Q S c : ℝ) (hc : 0 < c) (hQ : 0 ≤ Q) (hCS : R ^ 2 ≤ Q * S) :
    |R / c| ≤ Real.sqrt (Q / c) * Real.sqrt (S / c) := by
  rw [← Real.sqrt_mul (div_nonneg hQ hc.le)]
  apply Real.abs_le_sqrt
  have e1 : (R / c) ^ 2 = R ^ 2 / c ^ 2 := by ring
  have e2 : Q / c * (S / c) = Q * S / c ^ 2 := by ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right hCS (by positivity)

private lemma card_pos_real (d : Dim) (L : Side) :
    (0 : ℝ) < (Fintype.card (Torus d L) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)

private lemma firstProd {d : Dim} {L : Side} {n : ℕ} {F W : Spatial.Field d L}
    (hF : Spatial.FieldFirst n F) (hW : Spatial.FieldFirst n W) :
    Spatial.FieldFirst n (ColumnSwap.prodField F W) := by
  intro x σ τ h
  exact congrArg₂ (fun a b : ℝ => a * b) (hF x σ τ h) (hW x σ τ h)

private lemma avg_empty {p : Parameters} {i : Spatial.System} {d : Dim} {L : Side} {n : ℕ}
    (hL : ColumnSwap.laws p i d L n) (G : Spatial.Field d L) (hG : Spatial.FieldFirst n G) :
    ColumnSwap.avg p i ∅ G =
      (∑ x, ∑ a : ColumnSwap.Slots d L n, ColumnSwap.table p i ∅ a * G (ColumnSwap.pad a) x) /
        (Fintype.card (Torus d L) : ℝ) := by
  unfold ColumnSwap.avg mean
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : Spatial.shiftPins x (∅ : Finset (Torus d L)) = ∅ := by
    simp [Spatial.shiftPins]
  dsimp only
  rw [hs]
  exact (hL ∅).2.2 (fun σ => G σ x) (hG x)

private lemma normSq_empty {p : Parameters} {i : Spatial.System} {d : Dim} {L : Side} {n : ℕ}
    (hL : ColumnSwap.laws p i d L n) (F : Spatial.Field d L) (hF : Spatial.FieldFirst n F) :
    Spatial.normSq p i F =
      (∑ x, ∑ a : ColumnSwap.Slots d L n, ColumnSwap.table p i ∅ a * F (ColumnSwap.pad a) x ^ 2) /
        (Fintype.card (Torus d L) : ℝ) := by
  unfold Spatial.normSq mean
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : Spatial.First n (fun σ => F σ x ^ 2) := by
    intro σ τ h
    exact congrArg (fun y : ℝ => y ^ 2) (hF x σ τ h)
  dsimp only
  exact (hL ∅).2.2 _ hx

public theorem csJointCS : Parisi.csJointCSStatement := by
  unfold Parisi.csJointCSStatement
  intro p i d L n hL F W hF hW
  have hπ : ∀ a : ColumnSwap.Slots d L n, 0 ≤ ColumnSwap.table p i ∅ a := (hL ∅).1
  have hc := card_pos_real d L
  have hev : ColumnSwap.evalErr p i ∅ F W =
      (∑ x, ∑ a : ColumnSwap.Slots d L n,
        ColumnSwap.table p i ∅ a * (F (ColumnSwap.pad a) x * W (ColumnSwap.pad a) x)) /
        (Fintype.card (Torus d L) : ℝ) :=
    avg_empty hL (ColumnSwap.prodField F W) (firstProd hF hW)
  have hnF := normSq_empty hL F hF
  have hnW := normSq_empty hL W hW
  have hQ : 0 ≤ ∑ x, ∑ a : ColumnSwap.Slots d L n,
      ColumnSwap.table p i ∅ a * F (ColumnSwap.pad a) x ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun a _ => mul_nonneg (hπ a) (sq_nonneg _)
  have hCS : (∑ x, ∑ a : ColumnSwap.Slots d L n,
        ColumnSwap.table p i ∅ a * (F (ColumnSwap.pad a) x * W (ColumnSwap.pad a) x)) ^ 2 ≤
      (∑ x, ∑ a : ColumnSwap.Slots d L n,
        ColumnSwap.table p i ∅ a * F (ColumnSwap.pad a) x ^ 2) *
      (∑ x, ∑ a : ColumnSwap.Slots d L n,
        ColumnSwap.table p i ∅ a * W (ColumnSwap.pad a) x ^ 2) := by
    have h := weighted_cs (ι := Torus d L × ColumnSwap.Slots d L n)
      (fun z => ColumnSwap.table p i ∅ z.2) (fun z => F (ColumnSwap.pad z.2) z.1)
      (fun z => W (ColumnSwap.pad z.2) z.1) (fun z => hπ z.2)
    simpa only [Fintype.sum_prod_type] using h
  unfold Spatial.rms
  rw [hev, hnF, hnW]
  exact final_cs _ _ _ _ hc hQ hCS

end Parisi.ColumnSwap.Proofs
