module
public import Parisi.ColumnSwap.Statements.Schur

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial Parisi.ColumnSwap

private lemma csPoint_atom {d : Dim} {L : Side} (a : Atom d L) (b s z y : Torus d L)
    (σ : Config d L) (hu : UnitTest a.test)
    (hc : y - z ∉ offsets b s a.offsets →
      a.test (move σ z) = a.test (move (turn b s y σ) z)) :
    |a.scalar * a.test (move σ z) - a.scalar * a.test (move (turn b s y σ) z)|
      ≤ charge b s (y - z) a := by
  unfold charge
  by_cases h : y - z ∈ offsets b s a.offsets
  · simp only [h, ↓reduceIte]
    rw [← mul_sub, abs_mul]
    have h1 := abs_le.mp (hu (move σ z))
    have h2 := abs_le.mp (hu (move (turn b s y σ) z))
    have hs : |a.test (move σ z) - a.test (move (turn b s y σ) z)| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc |a.scalar| * |a.test (move σ z) - a.test (move (turn b s y σ) z)|
        ≤ |a.scalar| * 2 := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      _ = 2 * |a.scalar| := by ring
  · simp only [h, ↓reduceIte, hc h, sub_self, abs_zero, le_refl]

private lemma csPoint_list {α : Type*} (l : List α) (f g h : α → ℝ)
    (hl : ∀ a ∈ l, |f a - g a| ≤ h a) :
    |(l.map f).sum - (l.map g).sum| ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : |f x - g x| ≤ h x := hl x (by simp)
    have hxs := ih (fun a ha => hl a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons]
    have e : (f x + (xs.map f).sum) - (g x + (xs.map g).sum)
        = (f x - g x) + ((xs.map f).sum - (xs.map g).sum) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add hx hxs)

public theorem csEnvelopePoint : Parisi.csEnvelopePointStatement := by
  intro d L C b s z y σ hC
  have hval : ∀ τ : Config d L,
      C.value τ z = (C.atoms.map (fun a => a.scalar * a.test (move τ z))).sum :=
    fun τ => rfl
  have key := csPoint_list C.atoms
    (fun a => a.scalar * a.test (move σ z))
    (fun a => a.scalar * a.test (move (turn b s y σ) z))
    (charge b s (y - z))
    (fun a ha => csPoint_atom a b s z y σ (hC a ha).1 (hC a ha).2)
  unfold envelope
  rw [hval σ, hval (turn b s y σ)]
  exact key

end Parisi.ColumnSwap.Proofs
