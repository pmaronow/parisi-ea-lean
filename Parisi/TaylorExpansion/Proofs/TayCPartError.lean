module
public import Parisi.TaylorExpansion.Statements.Correction

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

private theorem tayCPartError_core (D Q S E w : ℝ) (hD : |D| ≤ E) (hS : |S| ≤ E)
    (hQ : |Q| ≤ w) (hE : 0 ≤ E) : |D * (1 + Q) - S| ≤ E * (1 + w) + E := by
  have hQ1 : |1 + Q| ≤ 1 + w := by
    calc |1 + Q| ≤ |(1:ℝ)| + |Q| := abs_add_le _ _
      _ = 1 + |Q| := by rw [abs_one]
      _ ≤ 1 + w := by linarith
  have hDQ : |D * (1 + Q)| ≤ E * (1 + w) := by
    rw [abs_mul]
    exact mul_le_mul hD hQ1 (abs_nonneg _) hE
  have hsub : |D * (1 + Q) - S| ≤ |D * (1 + Q)| + |S| := by
    have h := abs_add_le (D * (1 + Q)) (-S)
    rw [abs_neg, ← sub_eq_add_neg] at h
    exact h
  linarith

public theorem TayCPartError : Parisi.TayCPartErrorStatement := by
  intro d L hF m n R C P b s h hLoc a e G H hGH σ x

  have hQ : |P.value σ (x + h)| ≤ wordCost C n m := by
    unfold tayLocal at hLoc
    obtain ⟨hV, hW, hM⟩ := hLoc
    have hrep : tayRep (n + 4 * m) (4 * m) (4 * R + 1) (wordCost C n m) P.value := by
      unfold tayRep
      exact ⟨P, hV, hW, hM, rfl⟩
    unfold tayForms at hF
    obtain ⟨-, -, -, -, -, -, -, -, hb⟩ := hF
    exact hb (n + 4 * m) (4 * m) (4 * R + 1) (wordCost C n m) P.value hrep σ (x + h)
  have hE : 0 ≤ a * e := (abs_nonneg _).trans (hGH σ x)

  have hS : |oneSwap b s (x + h) (fun τ => G τ x) σ
      - oneSwap b s (x + h) (fun τ => H τ x) σ| ≤ a * e := by
    simp only [oneSwap, swapTest]
    exact hGH _ x
  have key : tayCPart P b s h G σ x - tayCPart P b s h H σ x =
      (G σ x - H σ x) * (1 + P.value σ (x + h)) -
        (oneSwap b s (x + h) (fun τ => G τ x) σ
          - oneSwap b s (x + h) (fun τ => H τ x) σ) := by
    simp only [tayCPart]
    ring
  rw [key]
  have hcore := tayCPartError_core _ _ _ _ _ (hGH σ x) hS hQ hE
  calc _ ≤ a * e * (1 + wordCost C n m) + a * e := hcore
    _ = a * (2 + wordCost C n m) * e := by ring

end Parisi.TaylorExpansion.Proofs
