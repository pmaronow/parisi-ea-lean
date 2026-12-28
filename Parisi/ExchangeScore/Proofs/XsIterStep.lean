module
public import Parisi.ExchangeScore.Statements.Orders

namespace Parisi.ExchangeScore.Proofs

public theorem XsIterStep : Parisi.XsIterStepStatement := by
  unfold Parisi.XsIterStepStatement
  intro p d L i B x s hD n U hn hS j

  have hF : Parisi.Spatial.First (n+2*j) (Parisi.xsIter n j x s U) := hS j
  have hR := hD (n+2*j) (Parisi.xsIter n j x s U) (by omega) hF

  have hE : Parisi.xsIter n (j+1) x s U =
      fun σ => Parisi.xsIter n j x s U σ * Parisi.Spatial.score (n+2*j) x s σ := by
    funext σ
    simp only [Parisi.xsIter, Finset.prod_range_succ, mul_assoc]
  unfold Parisi.xsClosed at hR ⊢
  rw [← hE] at hR
  obtain ⟨hcont, hderiv⟩ := hR

  have e : ∀ θ, Parisi.xsTerm p i B x s n U (j+1) θ =
      p.t ^ j * (p.t * Parisi.Spatial.along p i B x s (Parisi.xsIter n (j+1) x s U) θ) := by
    intro θ
    simp only [Parisi.xsTerm]
    ring
  have e2 : Parisi.xsTerm p i B x s n U (j+1) =
      fun θ => p.t ^ j * (p.t * Parisi.Spatial.along p i B x s (Parisi.xsIter n (j+1) x s U) θ) :=
    funext e
  constructor
  · rw [e2]
    exact continuousOn_const.mul hcont
  · intro θ hθ
    rw [e θ]
    exact (hderiv θ hθ).const_mul (p.t ^ j)

end Parisi.ExchangeScore.Proofs
