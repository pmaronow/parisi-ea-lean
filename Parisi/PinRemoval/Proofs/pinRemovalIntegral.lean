module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

open MeasureTheory

private theorem integrand_eq {I : Type} [Fintype I] [DecidableEq I] (v w : I → ℝ) (s : ℝ)
    (H T : (I → ℝ) → ℝ) (hT : ∀ x, PinRemoval.tr (w - v) H x = T x) :
    (fun z => T (Parisi.Local.heatPoint v w s z)) =
      fun z => ∑ i, (w i - v i) *
        Parisi.Local.secondDir H (Parisi.Local.heatPoint v w s z) (Pi.single i 1) := by
  funext z
  exact (hT _).symm

private theorem sum_integrable {I : Type} [Fintype I] [DecidableEq I] (v w : I → ℝ) (s : ℝ)
    (H : (I → ℝ) → ℝ)
    (hint : ∀ i, Integrable (fun z => Parisi.Local.secondDir H
      (Parisi.Local.heatPoint v w s z) (Pi.single i 1)) (Parisi.iid I).toMeasure) :
    Integrable (fun z => ∑ i, (w i - v i) *
      Parisi.Local.secondDir H (Parisi.Local.heatPoint v w s z) (Pi.single i 1))
      (Parisi.iid I).toMeasure :=
  integrable_finsetSum _ fun i _ => (hint i).const_mul (w i - v i)

private theorem integral_sum_eq {I : Type} [Fintype I] [DecidableEq I] (v w : I → ℝ) (s : ℝ)
    (H : (I → ℝ) → ℝ)
    (hint : ∀ i, Integrable (fun z => Parisi.Local.secondDir H
      (Parisi.Local.heatPoint v w s z) (Pi.single i 1)) (Parisi.iid I).toMeasure) :
    (∫ z, ∑ i, (w i - v i) *
        Parisi.Local.secondDir H (Parisi.Local.heatPoint v w s z) (Pi.single i 1)
      ∂(Parisi.iid I).toMeasure) =
      ∑ i, (w i - v i) * ∫ z, Parisi.Local.secondDir H
        (Parisi.Local.heatPoint v w s z) (Pi.single i 1) ∂(Parisi.iid I).toMeasure := by
  rw [integral_finsetSum _ fun i _ => (hint i).const_mul (w i - v i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

public theorem pinRemovalIntegral : Parisi.pinRemovalIntegralStatement := by
  intro I _ _ v w H T s hint hT
  have hfun := integrand_eq v w s H T hT
  have hsum := integral_sum_eq v w s H hint
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact sum_integrable v w s H hint
  · rw [hfun, hsum]
    unfold Parisi.Local.heatRate
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end Parisi.PinRemoval.Proofs
