module
public import Parisi.FiniteRecursion.Statements.Scalar

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory

private lemma suffix_fst_nil (p : Parameters) (ν : OrderLaw) :
    (suffix p ν []).1 = 1 := rfl

private lemma suffix_fst_cons (p : Parameters) (ν : OrderLaw) (a : UnitQ) (L : List UnitQ) :
    (suffix p ν (a :: L)).1 = a.val := rfl

private lemma unitQ_val_mem (a : UnitQ) : a.val ∈ Set.Icc (0 : ℝ) 1 := a.property

public theorem ListStart : Parisi.FiniteRecursion.ListStartStatement := by
  intro p ν L hL hmem
  refine ⟨⟨L.toFinset, ?_⟩, ?_, ?_⟩
  · filter_upwards [hmem] with y hy
    exact List.mem_toFinset.mpr hy
  · cases L with
    | nil =>
      rw [suffix_fst_nil]
      exact ⟨zero_le_one, le_rfl⟩
    | cons a L' =>
      rw [suffix_fst_cons]
      exact unitQ_val_mem a
  · cases L with
    | nil =>
      rw [suffix_fst_nil]
      filter_upwards [hmem] with y hy
      simp at hy
    | cons a L' =>
      rw [suffix_fst_cons]
      filter_upwards [hmem] with y hy
      rcases List.mem_cons.mp hy with h | h
      · rw [h]
      · have hlt : a < y := (List.pairwise_cons.mp hL).1 y h
        exact le_of_lt (Subtype.coe_lt_coe.mpr hlt)

end Parisi.FiniteRecursion.Proofs
