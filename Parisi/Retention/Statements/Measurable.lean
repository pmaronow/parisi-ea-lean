module
public import Parisi.Retention.Statements.Finite

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local

def retentionLawIntegralStatement : Prop :=
  ∀ (Ω Y : Type) [MeasurableSpace Ω] [MeasurableSpace Y]
    (L : Ω → Law Y) (f : Ω × Y → ℝ), Measurable L → Measurable f →
    Measurable (fun x => ∫ y, f (x, y) ∂(L x).toMeasure)

def retentionLawMapStatement : Prop :=
  ∀ (Ω Z Y : Type) [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    (ν : Law Z) (f : Ω × Z → Y), Measurable f →
    Measurable (fun x => ν.map (fun z => f (x, z)))

def retentionBoltzmannStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    Measurable (fun H : Spin V → ℝ => boltzmann H)

def retentionEnergyStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V],
    Measurable (fun x : Profile V × Noise V => profileEnergy p x.1 x.2)

def retentionRealizedStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V],
    Measurable (fun x : Profile V × Noise V => (profileKernel p x.1).realized x.2)

def retentionEnsembleStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V],
    Measurable (fun K : Profile V => profileEnsemble p K)

def retentionReplicasStatement : Prop :=
  ∀ (V : Type) [Fintype V], Measurable (replicas (X := Spin V))

def retentionTraceTestStatement : Prop :=
  ∀ (V : Type) [Fintype V] (i : V),
    Measurable (fun x : Profile V × (ℕ → Spin V) =>
      u x.2 0 1 i * weighted (x.1 i) x.2 0 1)

def retentionFirstStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V],
    Measurable (fun K : Profile V => first p K)

abbrev RetentionSiteArgs (V : Type) (i : V) :=
  ((Profile V × ℝ) × Noise (Outside i)) × (Outside i → ℝ)

def retentionIncidentTestStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (i : V),
    Measurable (fun x : RetentionSiteArgs V i × Spin (Outside i) =>
      2 * Real.cosh (x.1.1.1.2 + incident p x.1.1.1.1 i x.1.2 x.2))

def retentionCavityLawStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (i : V),
    Measurable (fun x : RetentionSiteArgs V i =>
      (deleteSite p x.1.1.1 i).realized x.1.2)

def retentionSiteMeasurableStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (i : V),
    Measurable (fun x : Profile V × ℝ => siteI p x.1 i x.2)

def retentionIncrementMeasurableStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V],
    Measurable (fun K : Profile V => increment p K)

def retentionSubsetSumStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (f : Finset V → ℝ → ℝ),
    (∀ s, Measurable (f s)) →
    Measurable (fun α => distinguished α (fun s => f s α))

def retentionMeansMeasurableStatement : Prop :=
  ∀ (p : Parameters) (X : System),
    Measurable (retentionMeanDeficit p X.K) ∧
    Measurable (fun α => distinguished α (fun s =>
      max (increment p (retained X.K α s) - optimum p) 0)) ∧
    Measurable (meanGap p X.K)

end Parisi
