module
public import Parisi.Typical.Statements.Density
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Closure

namespace Parisi.Typical.Proofs

open scoped NNReal

private theorem lipschitz_nonempty (X : Type) [MetricSpace X] :
    {g : C(X, ℝ) | ∃ K : ℝ≥0, LipschitzWith K g}.Nonempty :=
  ⟨ContinuousMap.const X 0, 0, LipschitzWith.const (0 : ℝ)⟩

private theorem lipschitz_inf_mem (X : Type) [MetricSpace X] :
    ∀ f ∈ {g : C(X, ℝ) | ∃ K : ℝ≥0, LipschitzWith K g},
      ∀ g ∈ {g : C(X, ℝ) | ∃ K : ℝ≥0, LipschitzWith K g},
        f ⊓ g ∈ {g : C(X, ℝ) | ∃ K : ℝ≥0, LipschitzWith K g} := by
  rintro f ⟨Kf, hf⟩ g ⟨Kg, hg⟩
  refine ⟨max Kf Kg, ?_⟩
  rw [ContinuousMap.coe_inf]
  exact hf.min hg

private theorem lipschitz_sup_mem (X : Type) [MetricSpace X] :
    ∀ f ∈ {g : C(X, ℝ) | ∃ K : ℝ≥0, LipschitzWith K g},
      ∀ g ∈ {g : C(X, ℝ) | ∃ K : ℝ≥0, LipschitzWith K g},
        f ⊔ g ∈ {g : C(X, ℝ) | ∃ K : ℝ≥0, LipschitzWith K g} := by
  rintro f ⟨Kf, hf⟩ g ⟨Kg, hg⟩
  refine ⟨max Kf Kg, ?_⟩
  rw [ContinuousMap.coe_sup]
  exact hf.max hg

public theorem TypicalLattice : Parisi.TypicalLatticeStatement := by
  intro X _ _ sep
  have hcl : closure {g : C(X, ℝ) | ∃ K : ℝ≥0, LipschitzWith K g} = ⊤ :=
    ContinuousMap.sublattice_closure_eq_top _ (lipschitz_nonempty X)
      (lipschitz_inf_mem X) (lipschitz_sup_mem X) sep
  exact dense_iff_closure_eq.mpr (by rw [hcl]; exact Set.top_eq_univ)

end Parisi.Typical.Proofs
