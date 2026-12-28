module
public import Parisi.GuerraFinite.Statements.Images

namespace Parisi.GuerraFinite.Proofs

open Parisi.Cascade Parisi.Local

private theorem sel_sum {T : Type} [DecidableEq T] (A : Finset T) (a b : T) (ha : a ∈ A) (f g : ℝ) :
    ∑ t : ↥A, (if a = t.val then f else 0) * (if b = t.val then g else 0) =
      if a = b then f * g else 0 := by
  rw [Finset.sum_eq_single (⟨a, ha⟩ : ↥A)]
  · by_cases h : a = b
    · subst h
      simp
    · simp [h, Ne.symm h]
  · intro t _ ht
    have h' : a ≠ t.val := fun h => ht (Subtype.ext h.symm)
    simp [h']
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem level_sum {V T : Type} [Fintype V] [DecidableEq T] (A : Finset T) (a b : T) (ha : a ∈ A)
    (g : ℝ) (hg : 0 ≤ g) (c1 c2 : V → ℝ) :
    ∑ t : ↥A, ∑ v : V, (if a = t.val then Real.sqrt g * c1 v else 0) *
        (if b = t.val then Real.sqrt g * c2 v else 0) =
      if a = b then g * ∑ v, c1 v * c2 v else 0 := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun v _ => sel_sum A a b ha (Real.sqrt g * c1 v) (Real.sqrt g * c2 v))]
  by_cases h : a = b
  · simp only [h, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    linear_combination (c1 v * c2 v) * Real.mul_self_sqrt hg
  · simp [h]

private theorem root_sum {V : Type} [Fintype V] (d0 : ℝ) (h0 : 0 ≤ d0) (c1 c2 : V → ℝ) :
    ∑ v : V, (Real.sqrt d0 * c1 v) * (Real.sqrt d0 * c2 v) = d0 * ∑ v, c1 v * c2 v := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  linear_combination (c1 v * c2 v) * Real.mul_self_sqrt h0

public theorem GFTreeGram : Parisi.GFTreeGramStatement := by
  intro V inst r S d c h0 hgap x y hx
  unfold Parisi.Local.lin Parisi.gfTreeCov Parisi.gfShared
  rw [Fintype.sum_sum_type]
  simp only [Parisi.gfTreeRow, Parisi.gfPack, Sum.elim_inl, Sum.elim_inr]
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  have key : ∀ i : Fin r,
      ∑ t : ↥(S i), ∑ v : V, (if child x.1 i = t.val then Real.sqrt (Parisi.gfGap d i) * c x.2 v
          else 0) * (if child y.1 i = t.val then Real.sqrt (Parisi.gfGap d i) * c y.2 v else 0) =
        if child x.1 i = child y.1 i then Parisi.gfGap d i * ∑ v, c x.2 v * c y.2 v else 0 :=
    fun i => level_sum (S i) _ _ (hx i) _ (hgap i) _ _
  rw [Finset.sum_congr rfl (fun i _ => key i)]
  rw [root_sum (d 0) h0 (c x.2) (c y.2)]
  simp only [Parisi.Local.lin]
  rw [add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

end Parisi.GuerraFinite.Proofs
