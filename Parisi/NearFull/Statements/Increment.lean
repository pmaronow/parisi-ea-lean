module
public import Parisi.NearFull.Statements.Transfer
public import Parisi.NearFull.Statements.Rows
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace Parisi
open Local Contracts

def nfTraceRow {V : Type} [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (i : V) : ℝ := ∑ j, K i j * pairQ p K i j

def nfSingle (p : Parameters) : ℝ := atField p (fun h => Real.log (2 * Real.cosh h))

def nfFacts {V : Type} [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V) : Prop :=
  (∀ i, Integrable (siteI p K i) (gaussianReal 0 p.γ.toNNReal)) ∧
  (∀ i, nfTotal p K - nfTotal p (cavityProfile K i) = atField p (siteI p K i)) ∧
  (∀ i, row K i = 0 → atField p (siteI p K i) = nfSingle p) ∧
  first p K = mean (nfTraceRow p K)

def nfFactsStatement : Prop :=
  ProfileStatement → ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V) (C : Radius), ValidProfile K → (∀ i, row K i ≤ C.val) → nfFacts p K

def nfAdditionStatement : Prop :=
  SpinKernelStatement →
  ∀ (p : Parameters) (U W V : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : U ⊕ W ≃ V) (A : Profile U) (B : Profile V),
    nfBlock e A B → nfFacts p A → nfFacts p B →
    ∀ i, atField p (siteI p B (nfLeft e i)) = atField p (siteI p A i)

def nfAverageFieldStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V),
    (∀ i, Integrable (siteI p K i) (gaussianReal 0 p.γ.toNNReal)) →
    Integrable (barI p K) (gaussianReal 0 p.γ.toNNReal) ∧
    atField p (barI p K) = mean (fun i => atField p (siteI p K i))

def nfFieldStatement : Prop :=
  SpinKernelStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V) (α : ℝ) (s : Finset V), s.Nonempty →
    nfFacts p (retained K α s) → nfFacts p (restored K α s) →
    atField p (barI p (restored K α s)) =
      nfFraction s * atField p (barI p (retained K α s)) + (1 - nfFraction s) * nfSingle p

def nfTraceRowStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (α : ℝ)
    (s : Finset V), let A := retained K α s
                   let B := restored K α s
                   (∀ i j : s, pairQ p B i.val j.val = pairQ p A i j) →
                   (∀ i : s, nfTraceRow p B i.val = nfTraceRow p A i) ∧
                   (∀ i ∉ s, nfTraceRow p B i = 0)

def nfTraceStatement : Prop :=
  SpinKernelStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V) (α : ℝ) (s : Finset V), s.Nonempty →
    nfFacts p (retained K α s) → nfFacts p (restored K α s) →
    first p (restored K α s) = nfFraction s * first p (retained K α s)

def nfCorrectionStatement : Prop :=
  SpinKernelStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V) (α : ℝ) (s : Finset V), s.Nonempty →
    nfFacts p (retained K α s) → nfFacts p (restored K α s) →
    correction p (restored K α s) = nfFraction s * correction p (retained K α s)

def nfIncrementStatement : Prop :=
  ProfileStatement → SpinKernelStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V) (C : Radius) (α : ℝ) (s : Finset V), ValidProfile K →
    (∀ i, row K i ≤ C.val) → α ∈ Ioo (1/2 : ℝ) 1 → s.Nonempty →
    increment p (restored K α s) =
      nfFraction s * increment p (retained K α s) + (1 - nfFraction s) * nfSingle p

end Parisi
