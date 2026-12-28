module
public import Parisi.FiniteRecursion.Statements.Scalar

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Filter Set

private lemma lowerSet_ae_eq (ν : OrderLaw) (l u s : ℝ)
    (h : ∀ᵐ y ∂ν.toMeasure, y.val ≤ l ∨ u ≤ y.val) (hls : l ≤ s) (hsu : s < u) :
    {x : UnitQ | x.val ≤ s} =ᵐ[ν.toMeasure] {x : UnitQ | x.val ≤ l} := by
  refine Filter.eventuallyEqSet_iff.2 (h.mono fun y hy => ?_)
  show y.val ≤ s ↔ y.val ≤ l
  rcases hy with hy | hy <;> constructor <;> intro h1 <;> linarith

public theorem NoMass : Parisi.FiniteRecursion.NoMassStatement := by
  intro ν l u h s hs
  obtain ⟨hls, hsu⟩ := hs
  unfold Parisi.FiniteRecursion.cumulative
  exact measureReal_congr (lowerSet_ae_eq ν l u s h hls hsu)

end Parisi.FiniteRecursion.Proofs
