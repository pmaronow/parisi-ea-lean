module
public import Parisi.Stability.Statements.Comparison
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Contracts

def stabilityEntry (C : Radius) (P : Law (Overlaps C.val)) : ℝ :=
  ∫ R, (R 0 1).val ∂P.toMeasure

def stabilityEmpirical (p : Parameters) (D : System) : ℝ :=
  mean fun i => average (profileEnsemble p D.K) (fun σ => weighted (D.K i) σ 0 1)

def stabilityMoment (Y : Law OrderLaw) : ℝ :=
  ∫ ν, moment ν 1 ∂Y.toMeasure

def stabilityPairMeasurableStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (f : Spin V × Spin V → ℝ),
    Measurable fun G : Law (Spin V) => ∫ σ, f (σ 0, σ 1) ∂(replicas G).toMeasure

def stabilityPairIntegrableStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : Ensemble V) (w : V → ℝ) (C : Radius),
    (∀ σ, |weighted w σ 0 1| ≤ C.val) →
    Measurable (fun G : Law (Spin V) => ∫ σ, weighted w σ 0 1 ∂(replicas G).toMeasure) →
    (∀ G : Law (Spin V), Integrable (fun σ => weighted w σ 0 1) (replicas G).toMeasure) ∧
    Integrable (fun G : Law (Spin V) => ∫ σ, weighted w σ 0 1 ∂(replicas G).toMeasure)
      P.toMeasure

def stabilityRowEntryStatement : Prop :=
  ∀ (C : Radius) (D : System) (i : D.V), row D.K i ≤ C.val →
    ∀ σ : ℕ → Spin D.V, |weighted (D.K i) σ 0 1| ≤ C.val ∧
      (clip C (weighted (D.K i) σ 0 1)).val = weighted (D.K i) σ 0 1

def stabilityCoordinateStatement : Prop :=
  ∀ C : Radius, Continuous (fun R : Overlaps C.val => (R 0 1).val) ∧
    (∀ P : Law (Overlaps C.val), Integrable (fun R => (R 0 1).val) P.toMeasure) ∧
    Continuous (stabilityEntry C)

def stabilityFullEntryStatement : Prop :=
  ProfileStatement →
  ∀ (p : Parameters) (C : Radius) (D : System), (∀ i, row D.K i ≤ C.val) →
    ∀ i, (∀ G : Law (Spin D.V),
        Integrable (fun σ => weighted (D.K i) σ 0 1) (replicas G).toMeasure) ∧
      Integrable (fun G : Law (Spin D.V) =>
        ∫ σ, weighted (D.K i) σ 0 1 ∂(replicas G).toMeasure) (profileEnsemble p D.K).toMeasure ∧
      stabilityEntry C (fullLaw p C D.K i) =
        average (profileEnsemble p D.K) (fun σ => weighted (D.K i) σ 0 1)

def stabilityEncloseStatement : Prop :=
  ∀ C : Radius, Measurable (enclose C) ∧
    ∀ P : Law Arr, stabilityEntry C (P.map (enclose C)) = ∫ R, (R 0 1).val ∂P.toMeasure

def stabilityMarginalStatement : Prop :=
  Measurable embed ∧ Measurable (fun R : Arr => R 0 1) ∧
  ∀ (ν : OrderLaw) (P : Law Arr), IsCascade ν P →
    (∫ R, (R 0 1).val ∂P.toMeasure) = moment ν 1

def stabilityMomentRegularStatement : Prop :=
  WeakLawsStatement → Continuous (fun ν : OrderLaw => moment ν 1) ∧
    ∀ Y : Law OrderLaw, Integrable (fun ν => moment ν 1) Y.toMeasure

def stabilityEnclosedEntryStatement : Prop :=
  CascadeClassificationStatement → WeakLawsStatement →
  ∀ (C : Radius) (Y : Law OrderLaw),
    Integrable (fun ν => stabilityEntry C (enclosed C ν)) Y.toMeasure ∧
    ∀ ν, stabilityEntry C (enclosed C ν) = moment ν 1

def stabilityEntryLimitStatement : Prop :=
  ProfileStatement → CascadeClassificationStatement → WeakLawsStatement →
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Y : Law OrderLaw),
    regular C D → convergesToMixture p C D Y →
    Tendsto (fun n => stabilityEmpirical p (D n)) atTop (𝓝 (stabilityMoment Y))

def stabilityComplementLimitStatement : Prop :=
  SensitivityStatement → ProfileStatement → CascadeClassificationStatement → WeakLawsStatement →
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Y : Law OrderLaw),
    regular C D → convergesToMixture p C D Y →
    Tendsto (fun n => stabilityComplement p (D n)) atTop (𝓝 (stabilityMoment Y))

end Parisi
