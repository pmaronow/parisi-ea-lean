module
public import Parisi.ColumnSwap.Statements.Reduction

namespace Parisi.ColumnSwap.Proofs
open Parisi.Spatial

private theorem expect_abs_le {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ}
    (hl : Parisi.ColumnSwap.laws p i d L n) (C : Finset (Torus d L)) (F W : Field d L)
    (x : Torus d L) (hF : FieldFirst n F) (hW : FieldFirst n W)
    (hb : ∀ σ y, |F σ y| ≤ 1) :
    |expect p i C (fun σ => F σ x * W σ x)| ≤ expect p i C (fun σ => |W σ x|) := by
  obtain ⟨hnn, _, hrep⟩ := hl C
  have hP : First n (fun σ => F σ x * W σ x) := by
    intro σ τ h
    have h1 : F σ x = F τ x := hF x σ τ h
    have h2 : W σ x = W τ x := hW x σ τ h
    show F σ x * W σ x = F τ x * W τ x
    rw [h1, h2]
  have hA : First n (fun σ => |W σ x|) := by
    intro σ τ h
    have h2 : W σ x = W τ x := hW x σ τ h
    show |W σ x| = |W τ x|
    rw [h2]
  have e1 : expect p i C (fun σ => F σ x * W σ x) = ∑ a : Parisi.ColumnSwap.Slots d L n,
      Parisi.ColumnSwap.table p i C a *
        (F (Parisi.ColumnSwap.pad a) x * W (Parisi.ColumnSwap.pad a) x) :=
    hrep _ hP
  have e2 : expect p i C (fun σ => |W σ x|) = ∑ a : Parisi.ColumnSwap.Slots d L n,
      Parisi.ColumnSwap.table p i C a * |W (Parisi.ColumnSwap.pad a) x| :=
    hrep _ hA
  rw [e1, e2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (hnn a), abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) (hb (Parisi.ColumnSwap.pad a) x)) (hnn a)

private theorem abs_mean_le {V : Type} [Fintype V] (a b : V → ℝ)
    (h : ∀ x, |a x| ≤ b x) : |Parisi.mean a| ≤ Parisi.mean b := by
  unfold Parisi.mean
  have hc : |((Fintype.card V : ℕ) : ℝ)| = ((Fintype.card V : ℕ) : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_div, hc]
  have hs : |∑ x, a x| ≤ ∑ x, b x :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => h x)
  gcongr

public theorem csCompare : Parisi.csCompareStatement := by
  intro p i d L n hl B F W t hF hW hb hcmp
  have hE : ∀ x : Torus d L, shiftPins x (∅ : Finset (Torus d L)) = ∅ :=
    fun x => by simp [shiftPins]
  have hA : Parisi.ColumnSwap.avg p i ∅ (fun σ x => |W σ x|)
      = Parisi.mean (fun x => expect p i ∅ (fun σ => |W σ x|)) := by
    unfold Parisi.ColumnSwap.avg
    simp only [hE]
  have hev : Parisi.ColumnSwap.evalErr p i B F W
      = Parisi.mean (fun x => expect p i (shiftPins x B) (fun σ => F σ x * W σ x)) := rfl
  have hS : ∑ x, expect p i (shiftPins x B) (fun σ => |W σ x|)
      ≤ t * ∑ x, expect p i ∅ (fun σ => |W σ x|) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hcmp x
  rw [hev, hA]
  refine (abs_mean_le _ _ fun x => expect_abs_le hl (shiftPins x B) F W x hF hW hb).trans ?_
  unfold Parisi.mean
  rw [← mul_div_assoc]
  gcongr

end Parisi.ColumnSwap.Proofs
