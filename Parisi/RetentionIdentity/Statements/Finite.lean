module
public import Parisi.Core.Interface
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts

def riD {V : Type} [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V) : ℝ :=
  ∫ z, Real.log (partition (profileEnergy p K z)) ∂(iid (Features V)).toMeasure

def riLogIntStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V),
    Integrable (fun z => Real.log (partition (profileEnergy p K z))) (iid (Features V)).toMeasure

def riEmptyStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [IsEmpty V] (p : Parameters) (K : Profile V),
    riD p K = 0

def riEmptyStepStatement : Prop :=
  SpinKernelStatement → riEmptyStatement

def riTotalStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V),
    (Fintype.card V : ℝ) * pressure p K = riD p K

def riValidStatement : Prop :=
  ∀ (V : Type) (K : Profile V), ValidProfile K →
    ∀ (a : ℝ), 0 < a → ∀ s : Finset V, ValidProfile (retained K a s)

def riSiteStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K → ∀ i : V,
    (∀ h, Real.log (2 * Real.cosh h) ≤ siteI p K i h ∧
      siteI p K i h ≤ Real.log (2 * Real.cosh h) + p.t * row K i / 2) ∧
    Integrable (siteI p K i) (gaussianReal 0 p.γ.toNNReal) ∧
    riD p K - riD p (cavityProfile K i) = atField p (siteI p K i)

def riTraceStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K →
    first p K = mean (fun i => ∑ j, K i j * pairQ p K i j)

def riFieldMeanStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K →
    Integrable (barI p K) (gaussianReal 0 p.γ.toNNReal) ∧
    atField p (barI p K) = mean (fun i => atField p (siteI p K i))

def riFieldMeanStepStatement : Prop :=
  riSiteStatement → riFieldMeanStatement

def riFiniteStatement : Prop :=
  riLogIntStatement ∧ riEmptyStatement ∧ riTotalStatement ∧ riValidStatement ∧
    riSiteStatement ∧ riTraceStatement ∧ riFieldMeanStatement

end Parisi
