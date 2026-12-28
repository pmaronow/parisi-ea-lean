module
public import Parisi.GuerraFinite.Statements.Restrictions
import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.PartitionPowLe

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory

public theorem GFIpMoments : Parisi.GFIpMomentsStatement := by
  intro X Ω mX mΩ μ hμ H d hH
  obtain ⟨hm, hg⟩ := hH
  intro ν hν
  have key : Integrable (fun ω => Parisi.gfExp ν H ω ^ 1) μ ∧
      Integrable (fun ω => (Parisi.gfExp ν H ω ^ 1)⁻¹) μ ∧
      (∫ ω, Parisi.gfExp ν H ω ^ 1 ∂μ) ≤ Real.exp (((1 : ℕ) : ℝ) ^ 2 * (d.toNNReal : ℝ) / 2) ∧
      (∫ ω, (Parisi.gfExp ν H ω ^ 1)⁻¹ ∂μ) ≤ Real.exp (((1 : ℕ) : ℝ) ^ 2 * (d.toNNReal : ℝ) / 2) :=
    OAI.IsingPerceptron.gaussian_partition_moments (μ := μ) (ν := ν)
      (H := Function.uncurry H) hm (v := fun _ => d.toNNReal) (K := (d.toNNReal : ℝ))
      (fun x => hg x) (fun _ => le_rfl) 1
  obtain ⟨h1, h2, h3, h4⟩ := key
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [pow_one] using h1
  · simpa only [pow_one] using h2
  · simpa only [pow_one, Nat.cast_one, one_pow, one_mul] using h3
  · simpa only [pow_one, Nat.cast_one, one_pow, one_mul] using h4

end Parisi.GuerraFinite.Proofs
