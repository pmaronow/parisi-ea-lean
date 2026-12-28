module
public import Parisi.Typical.Statements.Tests

namespace Parisi.Typical.Proofs

open MeasureTheory

private theorem contrast_expand (n : ℕ) (f : C(Parisi.Signed, ℝ))
    (G : Parisi.Arr → ℝ) (R : Parisi.Arr) :
    G R * Parisi.Typical.realContrast n f R =
      (n : ℝ) * (G R * f (R 0 n)) - ∑ j ∈ Finset.Ico 1 n, G R * f (R 0 j) := by
  unfold Parisi.Typical.realContrast
  rw [mul_sub, Finset.mul_sum]
  ring

private theorem weighted_pair_continuous (f : C(Parisi.Signed, ℝ)) (G : Parisi.Arr → ℝ)
    (hG : Continuous G) (j : ℕ) :
    Continuous (fun R : Parisi.Arr => G R * f (R 0 j)) := by
  exact hG.mul (f.continuous.comp ((continuous_apply j).comp (continuous_apply 0)))

private theorem weighted_pair_integrable (P : Parisi.Law Parisi.Arr)
    (f : C(Parisi.Signed, ℝ)) (G : Parisi.Arr → ℝ) (hG : Continuous G) (j : ℕ) :
    Integrable (fun R : Parisi.Arr => G R * f (R 0 j)) P.toMeasure := by
  exact (weighted_pair_continuous f G hG j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

public theorem TypicalExpandContrast : Parisi.TypicalExpandContrastStatement := by
  intro P n G f hG
  have hint : ∀ j : ℕ, Integrable (fun R : Parisi.Arr => G R * f (R 0 j)) P.toMeasure :=
    fun j => weighted_pair_integrable P f G hG j
  have hsum : Integrable (fun R : Parisi.Arr => ∑ j ∈ Finset.Ico 1 n, G R * f (R 0 j))
      P.toMeasure :=
    integrable_finsetSum _ (fun j _ => hint j)
  have hfun : (fun R : Parisi.Arr => G R * Parisi.Typical.realContrast n f R) =
      fun R : Parisi.Arr => (n : ℝ) * (G R * f (R 0 n)) -
        ∑ j ∈ Finset.Ico 1 n, G R * f (R 0 j) := by
    funext R
    exact contrast_expand n f G R
  rw [hfun, integral_sub ((hint n).const_mul (n : ℝ)) hsum, integral_const_mul,
    integral_finsetSum _ (fun j _ => hint j)]

end Parisi.Typical.Proofs
