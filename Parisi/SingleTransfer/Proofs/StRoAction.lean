module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open Parisi Parisi.ST Parisi.Local

variable {d : Dim} {L : Side}

private theorem sum_unit_pack (k : RoIndex d L) (z : RoIndex d L → ℝ) :
    ∑ j, roUnit k j * z j = z k := by
  simp [roUnit]

private theorem sum_comb_add (i : Col d L) (α β : ℝ) (z : RoIndex d L → ℝ) :
    ∑ j, (α * roUnit (.inl i) j + β * roUnit (.inr i) j) * z j
      = α * z (.inl i) + β * z (.inr i) := by
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sum_unit_pack]

private theorem sum_comb_sub (i : Col d L) (α β : ℝ) (z : RoIndex d L → ℝ) :
    ∑ j, (α * roUnit (.inl i) j - β * roUnit (.inr i) j) * z j
      = α * z (.inl i) - β * z (.inr i) := by
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sum_unit_pack]

private theorem lin_row_inl (Z : Finset (Col d L)) (u : ℝ) (i : Col d L)
    (z : RoIndex d L → ℝ) :
    lin (roRow Z u (.inl i)) z =
      if i ∈ Z then Real.cos u * z (.inl i) + Real.sin u * z (.inr i) else z (.inl i) := by
  unfold lin
  by_cases h : i ∈ Z
  · simp only [roRow, h, ↓reduceIte]
    exact sum_comb_add i _ _ z
  · simp only [roRow, h, ↓reduceIte]
    exact sum_unit_pack _ z

private theorem lin_row_inr (Z : Finset (Col d L)) (u : ℝ) (i : Col d L)
    (z : RoIndex d L → ℝ) :
    lin (roRow Z u (.inr i)) z =
      if i ∈ Z then Real.sin u * z (.inl i) - Real.cos u * z (.inr i) else z (.inr i) := by
  unfold lin
  by_cases h : i ∈ Z
  · simp only [roRow, h, ↓reduceIte]
    exact sum_comb_sub i _ _ z
  · simp only [roRow, h, ↓reduceIte]
    exact sum_unit_pack _ z

public theorem StRoAction : Parisi.StRoActionStatement := by
  intro d L Z u
  funext x
  obtain ⟨a, b⟩ := x
  apply Prod.ext
  · funext i
    show lin (roRow Z u (.inl i)) (Sum.elim a b) = rot Z u a b i
    rw [lin_row_inl]
    by_cases h : i ∈ Z
    · simp [rot, h]
    · simp [rot, h]
  · funext i
    show lin (roRow Z u (.inr i)) (Sum.elim a b) = companion Z u a b i
    rw [lin_row_inr]
    by_cases h : i ∈ Z
    · simp [companion, h]
    · simp [companion, h]

end Parisi.SingleTransfer.Proofs
