module
public import Parisi.RetentionIdentity.Statements.Finite

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

def riVariance {V : Type} (p : Parameters) (K : Profile V) (e : Edge V) : ℝ :=
  p.t * edgeEntry K e

def riRate {V : Type} [Fintype V] [DecidableEq V] (h : V → ℝ) (v : Edge V → ℝ) : ℝ :=
  ∑ e, v e * (1 - edgeMoment h v e)

def riSignTestStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (i j : V),
    Measurable (fun G : Law (Spin V) => twoPoint G i j) ∧
    ∀ G : Law (Spin V),
      Integrable (fun σ => sign (σ i) * sign (σ j)) G.toMeasure ∧ |twoPoint G i j| ≤ 1

def riPairRangeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V) (i j : V),
    Integrable (fun G => twoPoint G i j ^ 2) (profileEnsemble p K).toMeasure ∧
    0 ≤ pairQ p K i j ∧ pairQ p K i j ≤ 1

def riPairRangeStepStatement : Prop :=
  SpinKernelStatement → riSignTestStatement → riPairRangeStatement

def riSpinSumStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
      (i j : V) (e : Edge V), e.val = s(i,j) → ∀ z : Noise V,
    twoPoint ((profileKernel p K).realized z) i j =
      ∑ σ, spinWeight (amplitudes p K) z σ * edgeSign σ e

def riSpinSumStepStatement : Prop :=
  SpinKernelStatement → riSignTestStatement → riSpinSumStatement

def riEdgeMomentStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
      (i j : V) (e : Edge V), e.val = s(i,j) →
    Integrable (fun z => (∑ σ, spinWeight (amplitudes p K) z σ * edgeSign σ e)^2)
      (iid (Features V)).toMeasure ∧
    edgeMoment (fun _ => p.γ) (riVariance p K) e = pairQ p K i j

def riMomentStepStatement : Prop :=
  SpinKernelStatement → riPairRangeStatement → riSpinSumStatement → riEdgeMomentStatement

def riFiber {V : Type} [Fintype V] [DecidableEq V] (g : V → V → ℝ) (b : Sym2 V) : ℝ :=
  ∑ x : V × V with s(x.1, x.2) = b, g x.1 x.2

def riFiberStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (g : V → V → ℝ) (i j : V),
    riFiber g s(i,j) = if i = j then g i i else g i j + g j i

def riCountStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (g : V → V → ℝ) (F : Edge V → ℝ),
    (∀ i, g i i = 0) → (∀ (i j : V) (e : Edge V), e.val = s(i,j) → g i j = F e) →
    (∑ i, ∑ j, g i j) = 2 * ∑ e, F e

def riCountStepStatement : Prop :=
  riFiberStatement → riCountStatement

def riOrderedRateStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V),
    ValidProfile K →
    2 * riRate (fun _ => p.γ) (riVariance p K) =
      ∑ i, ∑ j, p.t * K i j * (1 - pairQ p K i j)

def riOrderedStepStatement : Prop :=
  riCountStatement → riEdgeMomentStatement → riOrderedRateStatement

def riRateCorrectionStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (p : Parameters) (K : Profile V), ValidProfile K →
    riRate (fun _ => p.γ) (riVariance p K) = 2 * Fintype.card V * correction p K

def riCorrectionStepStatement : Prop :=
  riOrderedRateStatement → riTraceStatement → riRateCorrectionStatement

def riFirstBoundsStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (p : Parameters) (K : Profile V), ValidProfile K →
    0 ≤ first p K ∧ first p K ≤ mean (row K)

def riFirstBoundsStepStatement : Prop :=
  riPairRangeStatement → riTraceStatement → riFirstBoundsStatement

def riEdgesStatement : Prop :=
  riRateCorrectionStatement ∧ riFirstBoundsStatement

end Parisi
