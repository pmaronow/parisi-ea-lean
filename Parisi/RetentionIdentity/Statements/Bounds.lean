module
public import Parisi.RetentionIdentity.Statements.Edges

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local

def riEll (h : ℝ) : ℝ := Real.log (2 * Real.cosh h)

def riC (p : Parameters) : ℝ := atField p riEll

def riGaussianSquareStatement : Prop :=
  ∀ p : Parameters, Integrable (fun h : ℝ => h^2) (gaussianReal 0 p.γ.toNNReal) ∧
    atField p (fun h => h^2) = p.γ

def riEllBoundsStatement : Prop :=
  ∀ h, Real.log 2 ≤ riEll h ∧ riEll h ≤ Real.log 2 + h^2 / 2

def riBaseStatement : Prop :=
  ∀ p : Parameters, Integrable riEll (gaussianReal 0 p.γ.toNNReal) ∧
    0 ≤ riC p ∧ Real.log 2 ≤ riC p ∧ riC p ≤ Real.log 2 + p.γ / 2

def riBaseStepStatement : Prop :=
  riGaussianSquareStatement → riEllBoundsStatement → riBaseStatement

def riSiteBoundsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K → ∀ i,
    riC p ≤ atField p (siteI p K i) ∧
    atField p (siteI p K i) ≤ riC p + p.t * row K i / 2

def riSiteBoundsStepStatement : Prop :=
  riBaseStatement → riSiteStatement → riSiteBoundsStatement

def riBarBoundsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K →
    riC p ≤ atField p (barI p K) ∧
    atField p (barI p K) ≤ riC p + p.t * mean (row K) / 2

def riBarBoundsStepStatement : Prop :=
  riSiteBoundsStatement → riFieldMeanStatement → riBarBoundsStatement

def riDropStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Profile V), ValidProfile K → ∀ i,
    ValidProfile (cavityProfile K i) ∧ Fintype.card (Outside i) + 1 = Fintype.card V ∧
    (∑ j, row K j) = (∑ j, row (cavityProfile K i) j) + 2 * row K i

def riSandwich {V : Type} [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V) : Prop :=
  Fintype.card V * riC p ≤ riD p K ∧
  riD p K ≤ Fintype.card V * riC p + p.t / 4 * ∑ i, row K i

def riExtendStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K → ∀ i,
    riSandwich p (cavityProfile K i) → riSandwich p K

def riExtendStepStatement : Prop :=
  riDropStatement → riSiteStatement → riSiteBoundsStatement → riExtendStatement

def riInductionStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V), ValidProfile K → riSandwich p K

def riPressureBoundsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K →
    Real.log 2 ≤ pressure p K ∧
    pressure p K ≤ Real.log 2 + p.γ / 2 + p.t / 4 * mean (row K)

def riNormalizePressureStatement : Prop :=
  riInductionStatement → riBaseStatement → riPressureBoundsStatement

def riIncrementPointStatement : Prop :=
  ∀ (c t R q u : ℝ), 0 ≤ c → 0 < t → 0 ≤ q → q ≤ R → c ≤ u → u ≤ c + t * R / 2 →
    |u - t / 4 * (R - q)| ≤ (c + 3 * t / 4 + 1) * (1 + R)

def riIncrementBoundStatement : Prop :=
  ∀ p : Parameters, ∃ B : ℝ, 0 < B ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V), ValidProfile K →
      |increment p K| ≤ B * (1 + mean (row K))

def riBoundsStatement : Prop :=
  riPressureBoundsStatement ∧ riIncrementBoundStatement

end Parisi
