module
public import Parisi.PinRemoval.Statements.Limit

namespace Parisi.PinRemoval.Proofs

open Filter Topology Parisi.PinRemoval

private theorem normed_tendsto {A X : Type} [Fintype X] (r : Finset A → X → ℝ) (b : X → ℝ)
    (hr : ∀ x, Tendsto (fun S => r S x) atTop (𝓝 (b x))) (hpos : 0 < ∑ x, b x) (x : X) :
    Tendsto (fun S => normed (r S) x) atTop (𝓝 (normed b x)) := by
  have hsum : Tendsto (fun S => ∑ v, r S v) atTop (𝓝 (∑ v, b v)) :=
    tendsto_finsetSum Finset.univ (fun v _ => hr v)
  exact (hr x).div hsum hpos.ne'

private theorem joint_tendsto {A X : Type} [Fintype X] (r : Finset A → X → ℝ) (b : X → ℝ)
    (hr : ∀ x, Tendsto (fun S => r S x) atTop (𝓝 (b x))) (hpos : 0 < ∑ x, b x)
    {n : ℕ} (t : Fin n → X) :
    Tendsto (fun S => joint (normed (r S)) t) atTop (𝓝 (joint (normed b) t)) :=
  tendsto_finsetProd Finset.univ (fun a _ => normed_tendsto r b hr hpos (t a))

public theorem pinRemovalRatio : Parisi.pinRemovalRatioStatement := by
  unfold pinRemovalRatioStatement
  intro A X _ r b hr hpos n f
  have key := tendsto_finsetSum (Finset.univ : Finset (Fin n → X))
    (fun t _ => (joint_tendsto r b hr hpos t).mul_const (f t))
  exact key

end Parisi.PinRemoval.Proofs
