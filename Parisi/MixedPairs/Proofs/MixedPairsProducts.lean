module
public import Parisi.MixedPairs.Statements.Replacement

namespace Parisi.MixedPairs.Proofs

private theorem mixedPairs_mul_bound {X : Type} [MeasurableSpace X] (f g : X → ℝ)
    (hf : Parisi.mixedPairsBounded 1 f) (hg : Parisi.mixedPairsBounded 1 g) :
    Parisi.mixedPairsBounded 1 (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun x => ?_⟩
  show |f x * g x| ≤ 1
  rw [abs_mul]
  have h1 : |f x| ≤ 1 := hf.2 x
  have h2 : |g x| ≤ 1 := hg.2 x
  have h3 : 0 ≤ |f x| := abs_nonneg _
  have h4 : 0 ≤ |g x| := abs_nonneg _
  nlinarith

private theorem mixedPairs_sq_bound {X : Type} [MeasurableSpace X] (f g : X → ℝ)
    (hf : Parisi.mixedPairsBounded 1 f) (hg : Parisi.mixedPairsBounded 1 g) :
    Parisi.mixedPairsBounded 4 (fun x => (f x - g x) ^ 2) := by
  refine ⟨(hf.1.sub hg.1).pow_const 2, fun x => ?_⟩
  show |(f x - g x) ^ 2| ≤ 4
  have h1 : |f x - g x| ≤ 2 := by
    have e1 := abs_sub (f x) (g x)
    have e2 : |f x| ≤ 1 := hf.2 x
    have e3 : |g x| ≤ 1 := hg.2 x
    linarith
  rw [abs_pow]
  have h0 : 0 ≤ |f x - g x| := abs_nonneg _
  calc |f x - g x| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 := by norm_num

public theorem MixedPairsProducts : Parisi.MixedPairsProductsStatement := by
  intro X _ f g hf hg
  exact ⟨mixedPairs_mul_bound f g hf hg, mixedPairs_sq_bound f g hf hg⟩

end Parisi.MixedPairs.Proofs
