module
public import Parisi.CascadeSamples.Statements.Array

namespace Parisi.CascadeSamples.Proofs

open OAI.IsingPerceptron

private lemma height_monotone {r : ℕ} (q : Fin (r+1) → UnitQ) (hq : StrictMono q) :
    Monotone (Parisi.CascadeSamples.height q) := by
  intro i j hij
  unfold Parisi.CascadeSamples.height Parisi.CascadeSamples.point
  apply Subtype.coe_le_coe.mpr
  apply hq.monotone
  apply Fin.mk_le_mk.mpr
  omega

private lemma height_zero_nonneg {r : ℕ} (q : Fin (r+1) → UnitQ) :
    0 ≤ Parisi.CascadeSamples.height q 0 :=
  (Parisi.CascadeSamples.point q 0).property.1

private lemma height_r_le_one {r : ℕ} (q : Fin (r+1) → UnitQ) :
    Parisi.CascadeSamples.height q r ≤ 1 :=
  (Parisi.CascadeSamples.point q r).property.2

public theorem PatchGram : Parisi.CascadeSamples.PatchGramStatement := by
  intro r q hq σ
  exact cascade_patch_gram r (height_monotone q hq) (height_zero_nonneg q)
    (height_r_le_one q) σ

end Parisi.CascadeSamples.Proofs
