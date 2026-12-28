module
public import Parisi.AuxKernel.Statements.Fields

namespace Parisi.AuxKernel.Proofs

private lemma sign_sq_one (s : Bool) : Parisi.sign s ^ 2 = 1 := by
  cases s <;> norm_num [Parisi.sign]

private lemma akStep_eq_lin (d : Parisi.Dim) (L : Parisi.Side)
    (a z : Parisi.Spatial.Vec d L) (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.akStep a z σ = Parisi.Local.lin (Parisi.akRow a σ) z := by
  simp only [Parisi.akStep, Parisi.Spatial.twist, Parisi.Local.lin, Parisi.akRow]
  apply Finset.sum_congr rfl
  intro x _
  ring

private lemma sqNorm_akRow (d : Parisi.Dim) (L : Parisi.Side)
    (a : Parisi.Spatial.Vec d L) (σ : Parisi.Spin (Parisi.Torus d L))
    (hδ : 0 ≤ Parisi.Spatial.delta d) :
    Parisi.Local.sqNorm (Parisi.akRow a σ) =
      Parisi.Spatial.delta d * Parisi.Spatial.sizeSq a := by
  simp only [Parisi.Local.sqNorm, Parisi.Spatial.sizeSq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Parisi.akRow]
  rw [mul_pow, mul_pow, Real.sq_sqrt hδ, sign_sq_one]
  ring

public theorem AKStepIdentity : Parisi.AKStepIdentityStatement := by
  intro d L hδ a σ
  exact ⟨fun z => akStep_eq_lin d L a z σ, sqNorm_akRow d L a σ hδ.le⟩

end Parisi.AuxKernel.Proofs
