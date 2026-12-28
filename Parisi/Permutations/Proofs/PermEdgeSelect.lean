module
public import Parisi.Permutations.Statements.Rate

namespace Parisi.Permutations.Proofs

private theorem permEdgeSelect_diag {V : Type} [Fintype V] [DecidableEq V]
    (f : Edge V → ℝ) (i : V) :
    (∑ e : Edge V, (if Sym2.mk i i = e.val then (1 : ℝ) else 0) * f e) = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  have hd : (Sym2.mk i i).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
  have hne : ¬ (Sym2.mk i i = e.val) := by
    intro h'
    apply e.property
    rw [← h']
    exact hd
  simp [hne]

private theorem permEdgeSelect_offdiag {V : Type} [Fintype V] [DecidableEq V]
    (f : Edge V → ℝ) (G : Profile V)
    (hf : ∀ (e : Edge V) i j, e.val = Sym2.mk i j → f e = G i j)
    (i j : V) (h : i ≠ j) :
    G i j = ∑ e : Edge V, (if Sym2.mk i j = e.val then (1 : ℝ) else 0) * f e := by
  have hnd : ¬ (Sym2.mk i j).IsDiag := by
    rw [Sym2.mk_isDiag_iff]
    exact h
  let a : Edge V := ⟨Sym2.mk i j, hnd⟩
  have hzero : ∀ b ∈ (Finset.univ : Finset (Edge V)), b ≠ a →
      (if Sym2.mk i j = b.val then (1 : ℝ) else 0) * f b = 0 := by
    intro b _ hb
    have hn : ¬ (Sym2.mk i j = b.val) := by
      intro h'
      exact hb (Subtype.ext h').symm
    simp [hn]
  have hc : Sym2.mk i j = a.val := rfl
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) hzero]
  simp only [hc]
  simp only [↓reduceIte, one_mul]
  exact (hf a i j rfl).symm

public theorem PermEdgeSelect : Parisi.PermEdgeSelectStatement := by
  intro V _ _ f G hG hf i j
  by_cases h : i = j
  · subst h
    rw [hG i, permEdgeSelect_diag f i]
  · exact permEdgeSelect_offdiag f G hf i j h

end Parisi.Permutations.Proofs
