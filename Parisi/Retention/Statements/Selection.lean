module
public import Parisi.Retention.Statements.Finite
public import Parisi.Retention.Statements.Growth

@[expose] public section
noncomputable section
open Filter Set Topology
namespace Parisi
open Local Contracts

def retentionCost (X : System) (α : ℝ) : Finset X.V → ℝ :=
  fun s => thin (retained X.K α s) + defect (retained X.K α s)

def retentionCostNonnegStatement : Prop :=
  ∀ (X : System) (α : ℝ) (s : Finset X.V), 0 ≤ retentionCost X α s

def retentionCostAddStatement : Prop :=
  ∀ (X : System) (α : ℝ), distinguished α (retentionCost X α) =
    distinguished α (fun s => thin (retained X.K α s)) +
    distinguished α (fun s => defect (retained X.K α s))

def retentionCostLimitStatement : Prop :=
  RetentionIdentityStatement → ∀ (_p : Parameters) (C : Radius) (D : ℕ → System),
    regular C D → ∀ α ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n => distinguished α (retentionCost (D n) α)) atTop (𝓝 0)

def retentionTestOrderStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (α : ℝ),
    α ∈ Ioo (0 : ℝ) 1 → distinguished α (fun _ : Finset V => 1) = 1 →
    ∀ (f g : Finset V → ℝ) (τ M c : ℝ),
      (∀ s, s.Nonempty → τ * f s ≤ c + M * g s) →
      τ * distinguished α f ≤ c + M * distinguished α g

def retentionWitnessStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (α : ℝ),
    α ∈ Ioo (0 : ℝ) 1 → distinguished α (fun _ : Finset V => 1) = 1 →
    ∀ (f g : Finset V → ℝ) (M ε τ : ℝ), 0 < M → 0 < ε → 0 < τ →
      (∀ s, s.Nonempty → f s ≤ M) → (∀ s, 0 ≤ g s) →
      2 * ε ≤ distinguished α f → M * distinguished α g < τ * ε →
      ∃ s : Finset V, s.Nonempty ∧ ε ≤ f s ∧ g s ≤ τ

def retentionSelectionStatement : Prop :=
  RetentionIdentityStatement →
    ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
      ∀ α ∈ Ioo (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
        (∃ᶠ n in atTop, 2 * ε ≤ retentionMeanDeficit p (D n).K α) →
        ∀ τ : ℝ, 0 < τ → ∃ X : System,
          (∀ i, row X.K i ≤ C.val / α) ∧
          thin X.K + defect X.K ≤ τ ∧ increment p X.K ≤ optimum p - ε

def retentionPointwiseStatement : Prop :=
  RetentionIdentityStatement → LowerStatement →
    ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
      ∀ α ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n => retentionMeanDeficit p (D n).K α) atTop (𝓝 0)

end Parisi
