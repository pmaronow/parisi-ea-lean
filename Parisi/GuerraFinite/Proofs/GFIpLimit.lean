module
public import Parisi.GuerraFinite.Statements.Restrictions
import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.PartitionPowLe

namespace Parisi.GuerraFinite.Proofs

public theorem GFIpLimit : Parisi.GFIpLimitStatement := by
  unfold Parisi.GFIpLimitStatement
  intro X Ω _ _ _ μ _ H d hH
  unfold Parisi.GFHasMarginals at hH
  obtain ⟨hm, hg⟩ := hH
  unfold Parisi.GFCutLimit
  intro ν _ s hpos hA
  have hmeas : ∀ n, MeasurableSet ((s n : Finset X) : Set X) :=
    fun n => (s n).measurableSet
  have hmem : ∀ x, ∀ᶠ n in Filter.atTop, x ∈ ((s n : Finset X) : Set X) :=
    fun x => (hA x).mono fun n hn => Finset.mem_coe.mpr hn
  exact OAI.IsingPerceptron.gaussian_log_restriction_expectation_tendsto
    (μ := μ) (ν := ν) (H := Function.uncurry H) hm
    (v := fun _ => d.toNNReal) (K := (d.toNNReal : ℝ))
    hg (fun _ => le_rfl) hmeas hmem hpos

end Parisi.GuerraFinite.Proofs
