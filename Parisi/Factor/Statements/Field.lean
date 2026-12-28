module
public import Parisi.Local.Profile

@[expose] public section
noncomputable section
namespace Parisi
open Local

variable {V : Type} [Fintype V] [DecidableEq V]

def faBond (x : Noise V) (i j : V) : ℝ :=
  if h : j ≠ i then x (Sum.inr ⟨s(i,j), by simpa [Sym2.mk_isDiag_iff] using Ne.symm h⟩)
  else 0

def faY (p : Parameters) (K : Profile V) (x : Noise V) (i : V) : ℝ :=
  ∑ j, Real.sqrt (p.t * K i j) * faBond x i j

def faField {E : Type} (p : Parameters) (K : Profile V) (ψ : ℝ → ℝ → E)
    (x : Noise V) (i : V) : E :=
  ψ (Real.sqrt p.γ * x (Sum.inl i)) (faY p K x i)

def faScale (p : Parameters) (C : Radius) (M : ℝ) : ℝ :=
  M * max (Real.sqrt p.γ) (Real.sqrt (2 * p.t * C.val))

def faRealLip (M : ℝ) (ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b c d, (ψ a b - ψ c d)^2 ≤ M^2 * ((a-c)^2 + (b-d)^2)

def faComplexLip (M : ℝ) (φ : ℝ → ℝ → ℂ) : Prop :=
  ∀ a b c d, ‖φ a b - φ c d‖^2 ≤ M^2 * ((a-c)^2 + (b-d)^2)

def faVecLip (s : ℝ) (W : Noise V → V → ℝ) : Prop :=
  ∀ x y, sqNorm (W x - W y) ≤ s^2 * sqNorm (x - y)

def faFieldGaugeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (σ : Spin V) (z : Noise V) (i : V),
    Real.sqrt p.γ * gaugeNoise σ z (Sum.inl i) = Real.sqrt p.γ * z (Sum.inl i) * sign (σ i) ∧
    faY p K (gaugeNoise σ z) i = sign (σ i) * fieldAtSite p K i z σ

def faFiberStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (e : Edge V),
    (∑ i : V, ∑ j : V, if s(i,j) = e.val then (1 : ℝ) else 0) = 2

def faIncidenceStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x : Noise V),
    (∀ e : Edge V, (∑ i : V, ∑ j : V, if s(i,j) = e.val then (1 : ℝ) else 0) = 2) →
    (∑ i, ∑ j, faBond x i j ^ 2) = 2 * ∑ e : Edge V, x (Sum.inr e)^2

def faRowEnergyStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (C : Radius) (i : V) (x y : Noise V), ValidProfile K → row K i ≤ C.val →
    (faY p K x i - faY p K y i)^2 ≤ p.t * C.val * ∑ j, faBond (x-y) i j ^ 2

def faEnergySumStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (C : Radius)
    (z : Noise V) (d : V → ℝ),
    (∀ i, d i ^ 2 ≤ p.t * C.val * ∑ j, faBond z i j ^ 2) →
    (∑ i, ∑ j, faBond z i j ^ 2) = 2 * ∑ e : Edge V, z (Sum.inr e)^2 →
    (∑ i, d i ^ 2) ≤ 2 * p.t * C.val * ∑ e : Edge V, z (Sum.inr e)^2

def faFieldSumStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (M : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : Noise V), faRealLip M ψ →
    sqNorm (faField p K ψ x - faField p K ψ y) ≤
      M^2 * (p.γ * (∑ i : V, (x-y) (Sum.inl i)^2) + ∑ i, (faY p K x i - faY p K y i)^2)

def faBlockScaleStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (C : Radius)
    (M : ℝ) (z : Noise V) (b : ℝ), b ≤ 2 * p.t * C.val * ∑ e : Edge V, z (Sum.inr e)^2 →
    M^2 * (p.γ * (∑ i : V, z (Sum.inl i)^2) + b) ≤ faScale p C M ^ 2 * sqNorm z

def faVectorStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (C : Radius) (M : ℝ) (ψ : ℝ → ℝ → ℝ),
    ValidProfile K → (∀ i, row K i ≤ C.val) → faRealLip M ψ →
    faVecLip (faScale p C M) (faField p K ψ)

end Parisi
