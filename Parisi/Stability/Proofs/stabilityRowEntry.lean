module
public import Parisi.Stability.Statements.Moment

namespace Parisi.Stability.Proofs

open Parisi.Local Set

private theorem abs_sign_eq_one_rowEntry (s : Bool) : |Parisi.sign s| = 1 := by
  cases s <;> simp [Parisi.sign]

private theorem abs_u_eq_one_rowEntry {V : Type} (σ : ℕ → Parisi.Spin V) (i j : ℕ) (x : V) :
    |Parisi.u σ i j x| = 1 := by
  unfold Parisi.u
  rw [abs_mul, abs_sign_eq_one_rowEntry, abs_sign_eq_one_rowEntry, mul_one]

private theorem abs_weighted_le_rowSum {V : Type} [Fintype V] (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (σ : ℕ → Parisi.Spin V) (i j : ℕ) :
    |Parisi.weighted w σ i j| ≤ ∑ x, w x := by
  unfold Parisi.weighted
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun x _ => ?_
  have h := abs_u_eq_one_rowEntry σ i j x
  exact le_of_eq (by rw [abs_mul, h, mul_one, abs_of_nonneg (hw x)])

private theorem abs_weighted_le_const {V : Type} [Fintype V] (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (C : ℝ) (hC : ∑ x, w x ≤ C) (σ : ℕ → Parisi.Spin V) (i j : ℕ) :
    |Parisi.weighted w σ i j| ≤ C :=
  (abs_weighted_le_rowSum w hw σ i j).trans hC

public theorem stabilityRowEntry : Parisi.stabilityRowEntryStatement := by
  unfold Parisi.stabilityRowEntryStatement
  intro C D i hrow σ
  have hw : ∀ x, 0 ≤ D.K i x := fun x => D.valid.2.1 i x
  have hsum : ∑ x, D.K i x ≤ C.val := hrow
  have hb : |Parisi.weighted (D.K i) σ 0 1| ≤ C.val :=
    abs_weighted_le_const (D.K i) hw C.val hsum σ 0 1
  refine ⟨hb, ?_⟩
  have hmem : Parisi.weighted (D.K i) σ 0 1 ∈ Icc (-C.val) C.val := abs_le.mp hb
  unfold Parisi.Local.clip
  rw [Set.projIcc_of_mem _ hmem]

end Parisi.Stability.Proofs
