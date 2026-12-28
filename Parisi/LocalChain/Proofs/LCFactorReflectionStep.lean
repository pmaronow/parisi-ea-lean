module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

public theorem LCFactorReflectionStep : Parisi.LCFactorReflectionStepStatement := by
  unfold Parisi.LCFactorReflectionStepStatement
  intro hConv hForm
  unfold Parisi.LCFactorReflectionStatement
  intro d L f r n R hOK q hq σ x y a
  cases f with
  | conv s =>
    have hT := (hConv (d := d) (L := L) s q hq).2.2
    simp only [factorValue]
    exact (hT x y (a - r)).symm
  | mult C =>
    have hEv : IsEven r C.value := (hOK C (List.mem_singleton_self _)).2
    have hR := (hForm C r).2 hEv
    simp only [factorValue, diag]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      exact hR σ x a
    · have h1 : ¬ (a - r - x = a - r - y) := fun h => hxy (sub_right_inj.mp h)
      simp only [hxy, h1, ↓reduceIte]

end Parisi.LocalChain.Proofs

public theorem Parisi.LCFactorReflectionStep : Parisi.LCFactorReflectionStepStatement :=
  Parisi.LocalChain.Proofs.LCFactorReflectionStep
