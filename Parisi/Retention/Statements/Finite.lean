module
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open Set
namespace Parisi
open Local Contracts

def retentionMeanDeficit {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (α : ℝ) : ℝ :=
  distinguished α (fun s => max (optimum p - increment p (retained K α s)) 0)

def retentionRestrictionStatement : Prop :=
  ∀ (X : System) (α : ℝ), 0 < α → ∀ s : Finset X.V,
    ValidProfile (retained X.K α s) ∧
      ∀ i : s, row (retained X.K α s) i ≤ row X.K i.val / α

def retentionMeanLeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (f : V → ℝ) (c : ℝ),
    (∀ i, f i ≤ c) → mean f ≤ c

def retentionSetBoundStatement : Prop :=
  RetentionIdentityStatement → ∀ p : Parameters, ∃ B : ℝ, 0 < B ∧
    ∀ (X : System) (α : ℝ), 0 < α → ∀ s : Finset X.V, s.Nonempty →
      |increment p (retained X.K α s) - optimum p| ≤
        |optimum p| + B * (1 + mean (row (retained X.K α s)))

def retentionAverageOrderStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (α : ℝ),
    α ∈ Ioo (0 : ℝ) 1 → distinguished α (fun _ : Finset V => 1) = 1 →
    ∀ (a B : ℝ) (f g r : Finset V → ℝ),
      (∀ s, s.Nonempty → 0 ≤ f s ∧ f s ≤ g s ∧ g s ≤ a + B * (1 + r s)) →
      0 ≤ distinguished α f ∧ distinguished α f ≤ distinguished α g ∧
      distinguished α g ≤ a + B * (1 + distinguished α r)

def retentionFixedBoundStatement : Prop :=
  RetentionIdentityStatement → ∀ (p : Parameters) (C : Radius) (α : ℝ), 0 < α →
    ∃ M : ℝ, 0 < M ∧ ∀ X : System, (∀ i, row X.K i ≤ C.val) →
      ∀ s : Finset X.V, s.Nonempty →
        max (optimum p - increment p (retained X.K α s)) 0 ≤ M

def retentionMeanEnvelopeStatement : Prop :=
  RetentionIdentityStatement → ∀ (p : Parameters) (C : Radius),
    ∃ M : ℝ, ∀ X : System, (∀ i, row X.K i ≤ C.val) →
      ∀ α ∈ Ioo (0 : ℝ) 1,
        0 ≤ retentionMeanDeficit p X.K α ∧
        retentionMeanDeficit p X.K α ≤ meanGap p X.K α ∧ meanGap p X.K α ≤ M

end Parisi
