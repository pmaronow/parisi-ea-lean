module
public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

public theorem LCOddFinish : Parisi.LCOddFinishStatement := by
  intro d L n R ψ r hmass hodd hcost hrep

  have hproj : Parisi.LCOddProjection ψ r = ψ.value := by
    funext σ y
    unfold Parisi.LCOddProjection
    have h := hodd σ y
    rw [h]
    ring

  unfold Parisi.LCOddRep at hrep ⊢
  obtain ⟨l, hl, hev, hgood⟩ := hrep

  have hw : (0 : ℝ) ≤ (ψ.width : ℝ) := Nat.cast_nonneg _
  have h1 : ψ.mass * (ψ.width : ℝ) ≤ 1 * (ψ.width : ℝ) :=
    mul_le_mul_of_nonneg_right hmass hw
  rw [one_mul] at h1
  refine ⟨l, le_trans hl (le_trans hcost h1), ?_, hgood⟩
  intro σ y
  have he := hev σ y
  rw [hproj] at he
  exact he

end Parisi.LocalChain.Proofs

public theorem Parisi.LCOddFinish : Parisi.LCOddFinishStatement :=
  Parisi.LocalChain.Proofs.LCOddFinish
