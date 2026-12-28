module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem constantForm_valid (d : Dim) (L : Side) (c : ℝ) (n R : ℕ) :
    (lcConstant d L c).Valid n R := by
  unfold Form.Valid lcConstant
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    simp
  · intro σ τ _
    rfl
  · simp
  · intro x hx
    simp at hx

private theorem constantForm_mass (d : Dim) (L : Side) (c : ℝ) :
    (lcConstant d L c).mass = |c| := by
  simp [lcConstant, Form.mass]

private theorem constantForm_value (d : Dim) (L : Side) (c : ℝ) (σ : Config d L)
    (x : Torus d L) : (lcConstant d L c).value σ x = c := by
  simp [lcConstant, Form.value]

private theorem walk_nil (d : Dim) (L : Side) (b : Torus d L) :
    lcWalk ([] : Chain d L) b = lcConstant d L (if b = 0 then 1 else 0) := rfl

private theorem len_nil (d : Dim) (L : Side) : Parisi.Spatial.len ([] : Chain d L) = 0 := rfl

private theorem chainWidth_nil (d : Dim) (L : Side) :
    Parisi.Spatial.chainWidth ([] : Chain d L) = 0 := rfl

public theorem LCWalkBase : Parisi.LCWalkBaseStatement := by
  intro _ d L n R b
  dsimp only
  rw [walk_nil d L b, len_nil d L, chainWidth_nil d L]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [zero_add]
    exact constantForm_valid d L _ n R
  · rw [constantForm_mass]
    by_cases hb : b = 0 <;> simp [lcCap, hb]
  · rfl
  · intro σ x
    rw [constantForm_value]
    by_cases hb : b = 0 <;> simp [Parisi.Spatial.matrix, Parisi.Spatial.identity, hb]

end Parisi.LocalChain.Proofs

public theorem Parisi.LCWalkBase : Parisi.LCWalkBaseStatement :=
  Parisi.LocalChain.Proofs.LCWalkBase
