module
public import Parisi.ColumnSwap.Statements.Reduction

namespace Parisi.ColumnSwap.Proofs

private theorem abs_mean_le_of_bound {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (a : ℝ)
    (h : ∀ x, |f x| ≤ a) : |Parisi.mean f| ≤ a := by
  unfold Parisi.mean
  have hN : (0:ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc |∑ x, f x| ≤ ∑ x, |f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : ι, a := Finset.sum_le_sum fun x _ => h x
    _ = (Fintype.card ι : ℝ) * a := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = a * (Fintype.card ι : ℝ) := mul_comm _ _

private theorem mean_sub_div {ι : Type} [Fintype ι] (f g : ι → ℝ) (c : ℝ) :
    Parisi.mean f - Parisi.mean g / c = Parisi.mean (fun x => f x - g x / c) := by
  unfold Parisi.mean
  have h : ∑ x, g x / c = (∑ x, g x) / c := by rw [Finset.sum_div]
  rw [Finset.sum_sub_distrib, h]
  ring

private theorem point_bound (p : Parisi.Parameters) (i : Parisi.Spatial.System) (d : Dim) (L : Side)
    (n : ℕ) (hl : Parisi.ColumnSwap.laws p i d L n) (B : Finset (Parisi.Torus d L))
    (G H : Parisi.Spatial.Field d L) (c a : ℝ)
    (hG : Parisi.Spatial.FieldFirst n G) (hH : Parisi.Spatial.FieldFirst n H)
    (hb : ∀ σ x, |G σ x - H σ x / c| ≤ a) (x : Parisi.Torus d L) :
    |Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => G σ x) -
      Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => H σ x) / c| ≤ a := by
  have hG' : Parisi.Spatial.First n (fun σ => G σ x) := hG x
  have hH' : Parisi.Spatial.First n (fun σ => H σ x) := hH x
  have hrep := hl (Parisi.Spatial.shiftPins x B)
  have hGr : Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => G σ x) =
      ∑ s : Parisi.ColumnSwap.Slots d L n,
        Parisi.ColumnSwap.table p i (Parisi.Spatial.shiftPins x B) s * G (Parisi.ColumnSwap.pad s) x :=
    hrep.2.2 (fun σ => G σ x) hG'
  have hHr : Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => H σ x) =
      ∑ s : Parisi.ColumnSwap.Slots d L n,
        Parisi.ColumnSwap.table p i (Parisi.Spatial.shiftPins x B) s * H (Parisi.ColumnSwap.pad s) x :=
    hrep.2.2 (fun σ => H σ x) hH'
  have hsum := hrep.2.1
  have hnn := hrep.1
  have key : Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => G σ x) -
      Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => H σ x) / c =
      ∑ s : Parisi.ColumnSwap.Slots d L n,
        Parisi.ColumnSwap.table p i (Parisi.Spatial.shiftPins x B) s *
          (G (Parisi.ColumnSwap.pad s) x - H (Parisi.ColumnSwap.pad s) x / c) := by
    rw [hGr, hHr, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [key]
  calc |∑ s : Parisi.ColumnSwap.Slots d L n,
        Parisi.ColumnSwap.table p i (Parisi.Spatial.shiftPins x B) s *
          (G (Parisi.ColumnSwap.pad s) x - H (Parisi.ColumnSwap.pad s) x / c)|
      ≤ ∑ s : Parisi.ColumnSwap.Slots d L n,
          |Parisi.ColumnSwap.table p i (Parisi.Spatial.shiftPins x B) s *
            (G (Parisi.ColumnSwap.pad s) x - H (Parisi.ColumnSwap.pad s) x / c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Parisi.ColumnSwap.Slots d L n,
          Parisi.ColumnSwap.table p i (Parisi.Spatial.shiftPins x B) s * a := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [abs_mul, abs_of_nonneg (hnn s)]
        exact mul_le_mul_of_nonneg_left (hb (Parisi.ColumnSwap.pad s) x) (hnn s)
    _ = a := by rw [← Finset.sum_mul, hsum, one_mul]

public theorem csAverageError : Parisi.csAverageErrorStatement := by
  unfold Parisi.csAverageErrorStatement
  intro p i d L n hl B G H c a hG hH hb
  have : Nonempty (Parisi.Torus d L) := ⟨fun _ => 0⟩
  unfold Parisi.ColumnSwap.avg
  rw [mean_sub_div]
  exact abs_mean_le_of_bound _ a fun x => point_bound p i d L n hl B G H c a hG hH hb x

end Parisi.ColumnSwap.Proofs
