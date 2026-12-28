module
public import Parisi.Local.Interface
public import Parisi.Cascade.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Contracts

def stabilitySlope (d : ℝ → ℝ) : Prop :=
  (∀ x, d (-x) = -d x) ∧ (∀ x, |d x| ≤ 1) ∧ LipschitzWith 1 d

def stabilityField (p : Parameters) (F : ℝ → ℝ) : Prop :=
  Differentiable ℝ F ∧ stabilitySlope (deriv F) ∧ Integrable F (gaussianReal 0 p.γ.toNNReal)

def stabilityProbe (F G : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv G x - deriv F x

def stabilityAdmissible (ψ : ℝ → ℝ) : Prop :=
  (∀ x, ψ (-x) = -ψ x) ∧ (∀ x y, |ψ x - ψ y| ≤ 2 * |x-y|) ∧
  Continuous ψ ∧ ∀ x, |ψ x| ≤ 2

def stabilityMeanDerivativeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (f : V → ℝ → ℝ),
    (∀ i, Differentiable ℝ (f i)) →
    Differentiable ℝ (fun x => mean (fun i => f i x)) ∧
    deriv (fun x => mean (fun i => f i x)) = fun x => mean (fun i => deriv (f i) x)

def stabilityMeanSlopeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (d : V → ℝ → ℝ),
    (∀ i, stabilitySlope (d i)) → stabilitySlope (fun x => mean (fun i => d i x))

def stabilityMeanFieldStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [Nonempty V] (f : V → ℝ → ℝ),
    (∀ i, stabilityField p (f i)) → stabilityField p (fun x => mean (fun i => f i x))

def stabilitySiteFieldStatement : Prop :=
  ProfileStatement → CavityEvaluationStatement →
  ∀ (p : Parameters) (C : Radius) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K → (∀ i, row K i ≤ C.val) →
    ∀ i, stabilityField p (siteI p K i)

def stabilityBarFieldStatement : Prop :=
  ProfileStatement → CavityEvaluationStatement →
  ∀ (p : Parameters) (C : Radius) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K → (∀ i, row K i ≤ C.val) →
    stabilityField p (barI p K)

def stabilityProbeDataStatement : Prop :=
  ∀ (F G : ℝ → ℝ), stabilitySlope (deriv F) → stabilitySlope (deriv G) →
    stabilityAdmissible (stabilityProbe F G)

def stabilityProbeProductsStatement : Prop :=
  ∀ (p : Parameters) (ψ d : ℝ → ℝ), stabilityAdmissible ψ → stabilitySlope d →
    Integrable (fun x => ψ x * d x) (gaussianReal 0 p.γ.toNNReal)

def stabilitySquareIntegralStatement : Prop :=
  ∀ (p : Parameters) (F G : ℝ → ℝ),
    let ψ := stabilityProbe F G
    Integrable (fun x => ψ x * deriv F x) (gaussianReal 0 p.γ.toNNReal) →
    Integrable (fun x => ψ x * deriv G x) (gaussianReal 0 p.γ.toNNReal) →
    Integrable (fun x => ψ x ^ 2) (gaussianReal 0 p.γ.toNNReal) ∧
    atField p (fun x => ψ x ^ 2) =
      atField p (fun x => ψ x * deriv G x) - atField p (fun x => ψ x * deriv F x)

def stabilitySquareBoundStatement : Prop :=
  SensitivityStatement →
  ∀ (p : Parameters) (C : Radius) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K K' : Profile V), ValidProfile K → ValidProfile K' →
    (∀ i, row K i ≤ C.val) → (∀ i, row K' i ≤ C.val) →
    stabilityField p (barI p K) → stabilityField p (barI p K') →
    let ψ := stabilityProbe (barI p K) (barI p K')
    stabilityAdmissible ψ ∧ Integrable (fun x => ψ x ^ 2) (gaussianReal 0 p.γ.toNNReal) ∧
    |atField p (fun x => ψ x ^ 2)| ≤
      2 * Real.sqrt (p.γ * amplitudeCost p K K' / Fintype.card V)

def stabilitySquareStatement : Prop :=
  SensitivityStatement → ProfileStatement → CavityEvaluationStatement →
  ∀ (p : Parameters) (C : Radius) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K K' : Profile V), ValidProfile K → ValidProfile K' →
    (∀ i, row K i ≤ C.val) → (∀ i, row K' i ≤ C.val) →
    let ψ := stabilityProbe (barI p K) (barI p K')
    (∀ x, HasDerivAt (fun z => barI p K' z - barI p K z) (ψ x) x) ∧
    stabilityAdmissible ψ ∧ Integrable (fun x => ψ x ^ 2) (gaussianReal 0 p.γ.toNNReal) ∧
    |atField p (fun x => ψ x ^ 2)| ≤
      2 * Real.sqrt (p.γ * amplitudeCost p K K' / Fintype.card V)

end Parisi
