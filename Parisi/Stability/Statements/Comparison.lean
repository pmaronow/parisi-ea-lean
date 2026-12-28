module
public import Parisi.Stability.Statements.Probe
public import Parisi.Stability.Statements.Segment

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Contracts

def stabilityComplement (p : Parameters) (D : System) : ℝ :=
  1 - oddField p D.K id / p.γ

def stabilityCenteredClose (p : Parameters) (D E : ℕ → System) : Prop :=
  ∀ h : ℝ, Tendsto (fun n =>
    (barI p (E n).K h - barI p (D n).K h) - (barI p (E n).K 0 - barI p (D n).K 0))
    atTop (𝓝 0)

def stabilityComplementClose (p : Parameters) (D E : ℕ → System) : Prop :=
  Tendsto (fun n => stabilityComplement p (E n) - stabilityComplement p (D n)) atTop (𝓝 0)

def stabilityCorrectionClose (p : Parameters) (D E : ℕ → System) : Prop :=
  Tendsto (fun n => correction p (E n).K - correction p (D n).K) atTop (𝓝 0)

def stabilityCostLimitsStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (K' : ∀ n, Profile (D n).V),
    closeCost p D K' →
    Tendsto (fun n => 2 * Real.sqrt (p.γ * amplitudeCost p (D n).K (K' n) /
      Fintype.card (D n).V)) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.sqrt (p.t * C.val * amplitudeCost p (D n).K (K' n) /
      (2 * Fintype.card (D n).V))) atTop (𝓝 0)

def stabilityCorrectionStatement : Prop :=
  SensitivityStatement →
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (K' : ∀ n, Profile (D n).V)
    (h : ∀ n, ValidProfile (K' n)),
    regular C D → regular C (changed D K' h) → closeCost p D K' →
      stabilityCorrectionClose p D (changed D K' h)

def stabilityIdentityStatement : Prop :=
  SensitivityStatement →
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (K' : ∀ n, Profile (D n).V)
    (h : ∀ n, ValidProfile (K' n)),
    regular C D → regular C (changed D K' h) → closeCost p D K' →
      stabilityComplementClose p D (changed D K' h)

def stabilityCenteredStatement : Prop :=
  SensitivityStatement → ProfileStatement → CavityEvaluationStatement →
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (K' : ∀ n, Profile (D n).V)
    (h : ∀ n, ValidProfile (K' n)),
    regular C D → regular C (changed D K' h) → closeCost p D K' →
      stabilityCenteredClose p D (changed D K' h)

def stabilityComparisonStatement : Prop :=
  SensitivityStatement → ProfileStatement → CavityEvaluationStatement →
  ∀ (p : Parameters) (C C' : Radius) (D : ℕ → System) (K' : ∀ n, Profile (D n).V)
    (h : ∀ n, ValidProfile (K' n)),
    regular C D → regular C' (changed D K' h) → closeCost p D K' →
    ∃ B : Radius, regular B D ∧ regular B (changed D K' h) ∧
      stabilityCenteredClose p D (changed D K' h) ∧
      stabilityComplementClose p D (changed D K' h) ∧
      stabilityCorrectionClose p D (changed D K' h)

end Parisi
