module
public import Parisi.ColumnSwap.Statements.Exchange

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

private lemma csRow_cs {X : Type} [Fintype X] (m c : X → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hm : ∑ y, m y ^ 2 ≤ a ^ 2) :
    ∑ y, |m y| * |c y| ≤ a * Real.sqrt (∑ y, c y ^ 2) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset X) (fun y => |m y|) (fun y => |c y|)
  simp only [sq_abs] at h1
  have h2 : Real.sqrt (∑ y, m y ^ 2) ≤ a := Real.sqrt_le_iff.mpr ⟨ha, hm⟩
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))

private lemma csRow_shift {d : Dim} {L : Side} (b s : Torus d L) (G : Test d L) (c : ℝ)
    (σ : Config d L) :
    ∑ y, (c - swapTest (y + b) (y + b + s) G σ) ^ 2 =
      ∑ z, (c - swapTest z (z + s) G σ) ^ 2 :=
  Equiv.sum_comp (Equiv.addRight b) (fun z => (c - swapTest z (z + s) G σ) ^ 2)

private lemma csTest_abs {d : Dim} {L : Side} (N : Node d L) (F : Field d L) (b s : Torus d L)
    (a : ℝ) (hrow : ∀ σ, RowBound (column N.chain b s σ) a)
    (hin : ∀ σ y, |N.input.value σ y| ≤ 1) (σ : Config d L) (x : Torus d L) :
    |testChange N F b s σ x| ≤ a * shiftedOsc F s σ x := by
  have hexp : testChange N F b s σ x =
      ∑ y, (F σ x - swapTest (y + b) (y + b + s) (fun τ => F τ x) σ) *
        column N.chain b s σ x y * N.input.value σ y := rfl
  have hm : ∑ y, (column N.chain b s σ x y) ^ 2 ≤ a ^ 2 := (hrow σ).2 x
  have hcs := csRow_cs (fun y => column N.chain b s σ x y)
    (fun y => F σ x - swapTest (y + b) (y + b + s) (fun τ => F τ x) σ) a (hrow σ).1 hm
  have hshift := csRow_shift b s (fun τ => F τ x) (F σ x) σ
  have key : ∑ y, |column N.chain b s σ x y| *
      |F σ x - swapTest (y + b) (y + b + s) (fun τ => F τ x) σ| ≤
      a * Real.sqrt (∑ z, (F σ x - swapTest z (z + s) (fun τ => F τ x) σ) ^ 2) := by
    rw [← hshift]
    exact hcs
  have hosc : shiftedOsc F s σ x =
      Real.sqrt (∑ z, (F σ x - swapTest z (z + s) (fun τ => F τ x) σ) ^ 2) := rfl
  have hterm : ∀ y ∈ (Finset.univ : Finset (Torus d L)),
      |(F σ x - swapTest (y + b) (y + b + s) (fun τ => F τ x) σ) *
          column N.chain b s σ x y * N.input.value σ y| ≤
        |column N.chain b s σ x y| *
          |F σ x - swapTest (y + b) (y + b + s) (fun τ => F τ x) σ| := by
    intro y _
    calc |(F σ x - swapTest (y + b) (y + b + s) (fun τ => F τ x) σ) *
          column N.chain b s σ x y * N.input.value σ y|
        = |column N.chain b s σ x y| *
            |F σ x - swapTest (y + b) (y + b + s) (fun τ => F τ x) σ| *
            |N.input.value σ y| := by
          rw [abs_mul, abs_mul]; ring
      _ ≤ |column N.chain b s σ x y| *
            |F σ x - swapTest (y + b) (y + b + s) (fun τ => F τ x) σ| * 1 :=
          mul_le_mul_of_nonneg_left (hin σ y) (by positivity)
      _ = _ := mul_one _
  rw [hexp, hosc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum hterm).trans key

public theorem csRowOsc : Parisi.csRowOscStatement := by
  intro d L N F b s a hrow hin σ x
  exact csTest_abs N F b s a hrow hin σ x

end Parisi.ColumnSwap.Proofs
