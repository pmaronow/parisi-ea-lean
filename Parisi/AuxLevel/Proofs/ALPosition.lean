module
public import Parisi.AuxLevel.Statements.Derivatives

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma noisePart_alAt (z : Parisi.Spatial.Inputs d L → ℝ) (i : Fin (Parisi.Spatial.depth d))
    (x : Torus d L) (t : ℝ) :
    Parisi.Spatial.noisePart (Parisi.alAt z i x t) = Parisi.Spatial.noisePart z := by
  funext a
  show Function.update z (Parisi.alIndex i x) t (.inl a) = z (.inl a)
  exact Function.update_of_ne (by simp [Parisi.alIndex]) _ _

private lemma pathPart_alAt_apply (z : Parisi.Spatial.Inputs d L → ℝ) (i : Fin (Parisi.Spatial.depth d))
    (x y : Torus d L) (t : ℝ) (j : Fin (Parisi.Spatial.depth d)) :
    Parisi.Spatial.pathPart (Parisi.alAt z i x t) j y =
      Parisi.Spatial.pathPart z j y +
        (if j = i ∧ y = x then t - z (Parisi.alIndex i x) else 0) := by
  show Function.update z (Parisi.alIndex i x) t (.inr (j, y)) = z (.inr (j, y)) +
    (if j = i ∧ y = x then t - z (Parisi.alIndex i x) else 0)
  by_cases h : j = i ∧ y = x
  · obtain ⟨rfl, rfl⟩ := h
    simp [Parisi.alIndex]
  · have hne : Sum.inr (j, y) ≠ Parisi.alIndex i x := by
      simpa [Parisi.alIndex] using h
    rw [Function.update_of_ne hne]
    simp [h]

private lemma sum_shift (z : Parisi.Spatial.Inputs d L → ℝ) (i : Fin (Parisi.Spatial.depth d))
    (x : Torus d L) (t : ℝ) (m : ℕ) :
    (∑ j : Fin (Parisi.Spatial.depth d),
        (if j.val < m then Parisi.Spatial.pathPart z j x +
          (if j = i then t - z (Parisi.alIndex i x) else 0) else 0)) =
      (∑ j : Fin (Parisi.Spatial.depth d), (if j.val < m then Parisi.Spatial.pathPart z j x else 0)) +
        (if i.val < m then t - z (Parisi.alIndex i x) else 0) := by
  have key : ∀ j : Fin (Parisi.Spatial.depth d),
      (if j.val < m then Parisi.Spatial.pathPart z j x +
          (if j = i then t - z (Parisi.alIndex i x) else 0) else 0) =
        (if j.val < m then Parisi.Spatial.pathPart z j x else 0) +
          (if j = i then (if i.val < m then t - z (Parisi.alIndex i x) else 0) else 0) := by
    intro j
    by_cases hj : j = i
    · subst hj
      by_cases hm : j.val < m <;> simp [hm]
    · simp [hj]
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma pathAt_alAt (z : Parisi.Spatial.Inputs d L → ℝ) (i : Fin (Parisi.Spatial.depth d))
    (x : Torus d L) (t : ℝ) (m : ℕ) :
    Parisi.Spatial.pathAt (Parisi.Spatial.pathPart (Parisi.alAt z i x t)) m =
      Parisi.Spatial.pathAt (Parisi.Spatial.pathPart z) m +
        (if i.val + 1 ≤ m then Real.sqrt (Parisi.Spatial.delta d) *
            (t - z (Parisi.alIndex i x)) else 0) • Pi.single x (1 : ℝ) := by
  funext y
  simp only [Parisi.Spatial.pathAt, pathPart_alAt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hy : y = x
  · subst hy
    rw [Pi.single_eq_same]
    simp only [and_true, mul_one]
    rw [sum_shift z i y t m]
    by_cases hm : i.val + 1 ≤ m
    · have hm' : i.val < m := hm
      simp only [hm, hm', ↓reduceIte, mul_add]
    · have hm' : ¬ i.val < m := fun h => hm h
      simp only [hm, hm', ↓reduceIte, add_zero]
  · simp [hy]

public theorem ALPosition : Parisi.ALPositionStatement := by
  unfold Parisi.ALPositionStatement Parisi.alPosition
  intro d L z i x m t
  exact ⟨noisePart_alAt z i x t, pathAt_alAt z i x t m⟩

end Parisi.AuxLevel.Proofs
