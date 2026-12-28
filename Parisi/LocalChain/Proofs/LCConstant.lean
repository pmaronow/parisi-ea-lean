module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs

private theorem lcConstant_valid (d : Dim) (L : Side) (c : ℝ) (n R : ℕ) :
    (Parisi.lcConstant d L c).Valid n R := by
  unfold Parisi.Spatial.Form.Valid
  intro a ha
  have hA : a = ⟨c, ∅, fun _ => 1⟩ := by
    simpa [Parisi.lcConstant] using ha
  subst hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Parisi.Spatial.UnitTest]
  · intro σ τ _
    rfl
  · simp [Parisi.lcConstant]
  · simp

private theorem lcConstant_mass (d : Dim) (L : Side) (c : ℝ) :
    (Parisi.lcConstant d L c).mass = |c| := by
  simp [Parisi.lcConstant, Parisi.Spatial.Form.mass]

public theorem LCConstant : Parisi.LCConstantStatement := by
  intro d L c n R
  dsimp only
  refine ⟨lcConstant_valid d L c n R, lcConstant_mass d L c, fun σ x => ?_⟩
  simp [Parisi.lcConstant, Parisi.Spatial.Form.value]

end Parisi.LocalChain.Proofs

public theorem Parisi.LCConstant : Parisi.LCConstantStatement :=
  Parisi.LocalChain.Proofs.LCConstant
