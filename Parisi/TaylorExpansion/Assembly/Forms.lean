module
public import Parisi.TaylorExpansion.Statements.Forms

public section
namespace Parisi
open Spatial

theorem tayForms_of_leaves (weaken : TayFormWeakenStatement) (add : TayFormAddStatement)
    (mulForm : TayFormMulStatement) (scaleForm : TayFormScaleStatement)
    (shift : TayFormMoveStatement) (swap : TayFormSwapStatement)
    (bound : TayFormBoundStatement) : TayFormsStatement := by
  intro geom d L
  refine ⟨weaken d L, ?_, ?_, add d L, mulForm d L, scaleForm d L, shift geom d L,
    swap d L, bound d L⟩
  · intro n
    refine ⟨⟨0, [⟨1, ∅, fun _ => 1⟩]⟩, ?_, le_rfl, ?_, ?_⟩
    · simp [Form.Valid, UnitTest, AtSites]
    · simp [Form.mass]
    · funext σ x
      simp [Form.value]
  · intro n
    exact ⟨⟨0, []⟩, by simp [Form.Valid], le_rfl, by simp [Form.mass], rfl⟩

end Parisi
