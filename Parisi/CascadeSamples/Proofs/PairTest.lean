module
public import Parisi.CascadeSamples.Statements.Marginal
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.CascadePair

namespace Parisi.CascadeSamples.Proofs

open MeasureTheory OAI.IsingPerceptron

private theorem entry01_eq_embed (r : ℕ) (q : Fin (r+1) → UnitQ) (σ : Parisi.CascadeSamples.Draws r)
    (hσ : Parisi.CascadeSamples.realEntries (Parisi.CascadeSamples.readArray q σ) =
      Parisi.CascadeSamples.patch q σ) :
    Parisi.CascadeSamples.readArray q σ 0 1 =
      embed (Parisi.CascadeSamples.point q (labeledCommonDepth r (σ 0) (σ 1))) := by
  apply Subtype.ext
  have hp : Parisi.CascadeSamples.patch q σ 0 1 =
      Parisi.CascadeSamples.height q (labeledCommonDepth r (σ 0) (σ 1)) := by
    unfold Parisi.CascadeSamples.patch diagonalPatch cascadeScalarArray
    simp
  have h := congrFun (congrFun hσ 0) 1
  rw [hp] at h
  exact h.trans rfl

private theorem entry01_integrand (r : ℕ) (q : Fin (r+1) → UnitQ) (f : C(Signed, ℝ))
    (σ : Parisi.CascadeSamples.Draws r)
    (hσ : Parisi.CascadeSamples.realEntries (Parisi.CascadeSamples.readArray q σ) =
      Parisi.CascadeSamples.patch q σ) :
    f (Parisi.CascadeSamples.readArray q σ 0 1) =
      cascadeScalarArray r (Parisi.CascadeSamples.values q f) σ 0 1 := by
  rw [entry01_eq_embed r q σ hσ]
  rfl

public theorem PairTest : Parisi.CascadeSamples.PairTestStatement := by
  intro r b q hb hσ f
  have hint :
      (∫ σ, f (Parisi.CascadeSamples.readArray q σ 0 1) ∂cascadeReplicaLaw r b) =
        ∫ σ, cascadeScalarArray r (Parisi.CascadeSamples.values q f) σ 0 1 ∂cascadeReplicaLaw r b :=
    integral_congr_ae (ae_of_all _ (fun σ => entry01_integrand r q f σ (hσ σ)))
  rw [hint]
  exact cascade_pair_integral r b hb (Parisi.CascadeSamples.values q f)

end Parisi.CascadeSamples.Proofs
