module
public import Parisi.Factor.Statements.Covariance
public import Parisi.Factor.Statements.Width

@[expose] public section
noncomputable section
namespace Parisi
open Local Contracts

def faCost (D : ℝ) (n : ℕ) (s L : ℝ) : ℝ :=
  D * ((s * L) * Fintype.card (Pairs n))

def faRealBoundStatement : Prop :=
  GaussianStatement → ∀ D : ℝ, 0 < D → faMaxBound D →
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (p : Parameters)
      (K : Profile V) (n : ℕ) (F : Test n) (s L : ℝ) (Q : Law (FaSample V))
      (P : Law (Noise V)) (W : Noise V → V → ℝ),
      ValidProfile K → 0 ≤ s → 0 ≤ L → lip L F → faVecLip s W →
      faCoupled p K Q P → faSpinData p K F Q → faRegular P W →
      (∑ i, |faRealCov Q K F W i|) ≤ faCost D n s L * (Fintype.card V * Real.sqrt (thin K))

def faComponentStatement : Prop :=
  GaussianStatement → ∀ D : ℝ, 0 < D → faMaxBound D →
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (p : Parameters)
      (K : Profile V) (C : Radius) (n : ℕ) (F : Test n) (L M : ℝ) (φ : ℝ → ℝ → ℂ)
      (Q : Law (FaSample V)) (P : Law (Noise V)) (π : ℂ →L[ℝ] ℝ),
      ValidProfile K → (∀ i, row K i ≤ C.val) → 0 ≤ L → 0 ≤ M → lip L F →
      faComplexLip M φ → faCoupled p K Q P → faSpinData p K F Q → faFieldData p K φ P →
      faTransferred p K F φ Q → (∀ z, |π z| ≤ ‖z‖) →
      (∑ i, |π (factorCov p K i F φ)|) ≤
        faCost D n (faScale p C M) L * (Fintype.card V * Real.sqrt (thin K))

def faNormalizeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (z : V → ℂ) (A r : ℝ), 0 ≤ r →
    (∑ i, |(z i).re|) ≤ A * (Fintype.card V * r) →
    (∑ i, |(z i).im|) ≤ A * (Fintype.card V * r) →
    mean (fun i => ‖z i‖) ≤ (1 + 2 * A) * r

def faUniformStatement : Prop :=
  ∀ D : ℝ, 0 < D → faMaxBound D → GaussianStatement → GaugeStatement → ReplicasStatement →
  ∀ (p : Parameters) (C : Radius) (n : ℕ) (L M : ℝ), 2 ≤ n → 0 ≤ L → 0 ≤ M →
    let B := 1 + 2 * faCost D n (faScale p C M) L
    0 < B ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V)
      (F : Test n) (φ : ℝ → ℝ → ℂ), ValidProfile K → (∀ i, row K i ≤ C.val) →
      lip L F → faComplexLip M φ →
      (∀ i, factorIntegrable p K i F φ) ∧
      mean (fun i => ‖factorCov p K i F φ‖) ≤ B * Real.sqrt (thin K)

end Parisi
