module
public import Parisi.Stability.Statements.Limit

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Contracts

def stabilityFieldClose (p : Parameters) (D E : ℕ → System) : Prop :=
  Tendsto (fun n => atField p (barI p (E n).K) - atField p (barI p (D n).K)) atTop (𝓝 0)

def stabilityRegularCompStatement : Prop :=
  ∀ (C : Radius) (D : ℕ → System) (k : ℕ → ℕ),
    regular C D → Tendsto k atTop atTop → regular C (D ∘ k)

def stabilityMixtureCompStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Y : Law OrderLaw) (k : ℕ → ℕ),
    convergesToMixture p C D Y → Tendsto k atTop atTop → convergesToMixture p C (D ∘ k) Y

def stabilityExtractStatement : Prop :=
  TypicalStatement →
  ∀ (p : Parameters) (C : Radius) (D E : ℕ → System), regular C D → regular C E →
    ∃ (k : ℕ → ℕ) (Y Z : Law OrderLaw), Tendsto k atTop atTop ∧
      regular C (D ∘ k) ∧ regular C (E ∘ k) ∧
      convergesToMixture p C (D ∘ k) Y ∧ convergesToMixture p C (E ∘ k) Z

def stabilityClusterFieldStatement : Prop :=
  FiniteRecursionStatement → WeakLawsStatement →
  ∀ (p : Parameters) (D E : ℕ → System) (Y Z : Law OrderLaw),
    stabilityCluster p D Y → stabilityCluster p E Z →
    stabilityCenteredClose p D E → stabilityComplementClose p D E →
    stabilityFieldClose p D E

def stabilityAllFieldsStatement : Prop :=
  SensitivityStatement → ProfileStatement → FiniteRecursionStatement → TypicalStatement →
  LowerStatement → CascadeClassificationStatement → WeakLawsStatement →
  ∀ (p : Parameters) (C : Radius) (D E : ℕ → System),
    regular C D → regular C E → stabilityCenteredClose p D E → stabilityComplementClose p D E →
    stabilityFieldClose p D E

def stabilityIncrementStatement : Prop :=
  ∀ (p : Parameters) (D E : ℕ → System), stabilityFieldClose p D E →
    stabilityCorrectionClose p D E →
    Tendsto (fun n => increment p (E n).K - increment p (D n).K) atTop (𝓝 0)

end Parisi
