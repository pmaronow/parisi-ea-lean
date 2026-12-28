module
public import Parisi.Retention.Statements.Selection
public import Parisi.Retention.Statements.Measurable

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Parisi
open Local Contracts

def retentionBoundedIntegralStatement : Prop :=
  ∀ (f : ℝ → ℝ) (B : ℝ), Measurable f →
    (∀ α ∈ Ioo (0 : ℝ) 1, 0 ≤ f α ∧ f α ≤ B) →
    IntegrableOn f (Ioo (0 : ℝ) 1) ∧ 0 ≤ ∫ α in Ioo (0 : ℝ) 1, f α

def retentionIntegrableStatement : Prop :=
  RetentionIdentityStatement → ∀ (p : Parameters) (C : Radius) (X : System),
    (∀ i, row X.K i ≤ C.val) →
    IntegrableOn (retentionMeanDeficit p X.K) (Ioo (0 : ℝ) 1) ∧
    IntegrableOn (meanGap p X.K) (Ioo (0 : ℝ) 1) ∧
    0 ≤ ∫ α in Ioo (0 : ℝ) 1, meanGap p X.K α

def retentionDominatedStatement : Prop :=
  ∀ (F : ℕ → ℝ → ℝ) (B : ℝ),
    (∀ n, IntegrableOn (F n) (Ioo (0 : ℝ) 1)) →
    (∀ n, ∀ α ∈ Ioo (0 : ℝ) 1, 0 ≤ F n α ∧ F n α ≤ B) →
    (∀ α ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => F n α) atTop (𝓝 0)) →
    Tendsto (fun n => ∫ α in Ioo (0 : ℝ) 1, F n α) atTop (𝓝 0)

def retentionIntegratedStatement : Prop :=
  RetentionIdentityStatement → LowerStatement →
    ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
      Tendsto (fun n => ∫ α in Ioo (0 : ℝ) 1,
        retentionMeanDeficit p (D n).K α) atTop (𝓝 0)

def retentionGapBalanceStatement : Prop :=
  ∀ (p : Parameters) (X : System) (α : ℝ),
    distinguished α (fun _ : Finset X.V => 1) = 1 →
    meanGap p X.K α =
      2 * retentionMeanDeficit p X.K α + meanIncrement p X.K α - optimum p

def retentionIntegrateBalanceStatement : Prop :=
  ∀ (f g h : ℝ → ℝ) (P : ℝ),
    IntegrableOn f (Ioo (0 : ℝ) 1) →
    IntegrableOn g (Ioo (0 : ℝ) 1) →
    IntegrableOn h (Ioo (0 : ℝ) 1) →
    (∀ α ∈ Ioo (0 : ℝ) 1, f α = 2 * g α + h α - P) →
    (∫ α in Ioo (0 : ℝ) 1, f α) =
      2 * (∫ α in Ioo (0 : ℝ) 1, g α) + (∫ α in Ioo (0 : ℝ) 1, h α) - P

def retentionPressureBalanceStatement : Prop :=
  RetentionIdentityStatement → ∀ (p : Parameters) (C : Radius) (X : System),
    (∀ i, row X.K i ≤ C.val) →
    (∫ α in Ioo (0 : ℝ) 1, meanGap p X.K α) =
      2 * (∫ α in Ioo (0 : ℝ) 1, retentionMeanDeficit p X.K α) +
        pressure p X.K - optimum p

def retentionRemainderStatement : Prop :=
  ∀ (N : ℕ → ℕ) (r : ℕ → ℝ) (t : ℝ), Tendsto N atTop atTop →
    Tendsto r atTop (𝓝 1) →
    Tendsto (fun n => t / 4 * max (r n - (1 - 1 / (N n : ℝ))) 0) atTop (𝓝 0)

def retentionSqueezeStatement : Prop :=
  RetentionIdentityStatement → LowerStatement → PermutationsStatement →
    ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
      Tendsto (fun n => ∫ α in Ioo (0 : ℝ) 1, meanGap p (D n).K α) atTop (𝓝 0)

end Parisi
