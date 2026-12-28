module
public import Parisi.PinLikelihood.Statements.Rows

public section
open scoped Classical
namespace Parisi
open Local Spatial

theorem plRowGram_of_edges (profile : plProfileStatement) (en : plEnumerateStatement)
    (sq : plEdgeSquareStatement) (diag : plDiagonalRowStatement)
    (off : plOffDiagonalStatement) : plRowGramStatement := by
  intro p d L B y w
  by_cases h : y = w
  · subst w
    rw [ite_eq_left rfl]
    exact diag en sq profile p d L B y
  · rw [ite_eq_right h]
    exact off p d L B y w h

theorem plVarianceNonneg_of_rows (rows : plRowGramStatement) : plVarianceNonnegStatement := by
  intro p d L B y
  have h := rows p d L B y y
  rw [ite_eq_left rfl] at h
  rw [← h]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem plRowSupport : plRowSupportStatement := by
  intro p d L B y c hc
  cases c with
  | inl x => rfl
  | inr e => simp [plRow, hc]

end Parisi
