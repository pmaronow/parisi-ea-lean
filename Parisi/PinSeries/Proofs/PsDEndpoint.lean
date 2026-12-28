module
public import Parisi.PinSeries.Statements.Derivatives

namespace Parisi.PinSeries.Proofs

private theorem psDEndpoint_aux (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ k : ℕ, ContinuousOn (f k) (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (hu : Parisi.psDUniform f)
    (hint : ∀ θ ∈ Set.Ioo (0:ℝ) 1, HasSum (fun k => f k θ) (g θ)) :
    ∀ θ ∈ Set.Icc (0:ℝ) 1, HasSum (fun k => f k θ) (g θ) := by
  obtain ⟨u, hus, hbd⟩ := hu
  have hsum : ∀ θ ∈ Set.Icc (0:ℝ) 1, Summable (fun k => f k θ) := fun θ hθ =>
    Summable.of_norm_bounded hus (fun k => hbd k θ hθ)
  have hF : ContinuousOn (fun θ => ∑' k, f k θ) (Set.Icc 0 1) :=
    continuousOn_tsum hf hus (fun k θ hθ => hbd k θ hθ)
  have heqIoo : Set.EqOn (fun θ => ∑' k, f k θ) g (Set.Ioo (0:ℝ) 1) :=
    fun θ hθ => (hint θ hθ).tsum_eq
  have hsub : Set.Icc (0:ℝ) 1 ⊆ closure (Set.Ioo (0:ℝ) 1) :=
    (closure_Ioo zero_ne_one).symm.subset
  have heq : Set.EqOn (fun θ => ∑' k, f k θ) g (Set.Icc (0:ℝ) 1) :=
    Set.EqOn.of_subset_closure heqIoo hF hg Set.Ioo_subset_Icc_self hsub
  intro θ hθ
  have h1 : HasSum (fun k => f k θ) (∑' k, f k θ) := (hsum θ hθ).hasSum
  have h2 : (∑' k, f k θ) = g θ := heq hθ
  rwa [h2] at h1

public theorem PsDEndpoint : Parisi.PsDEndpointStatement := by
  intro f g hf hg hu hint
  exact psDEndpoint_aux f g hf hg hu hint

end Parisi.PinSeries.Proofs
