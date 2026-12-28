module
public import Parisi.Local.Profile
public import Parisi.Core.Interface
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Parisi
open Local Contracts

abbrev sensNoise (V : Type) := (iid (Features V)).toMeasure

section
variable {V : Type} [Fintype V] [DecidableEq V]

def sensThermal (a z : Noise V) (F : Spin V → ℝ) : ℝ :=
  ∑ σ, spinWeight a z σ * F σ

def sensMag (a : Noise V) (j : Features V) (z : Noise V) : ℝ :=
  sensThermal a z (fun σ => feature σ j)

def sensQ (a : Noise V) (j : Features V) : ℝ :=
  ∫ z, sensMag a j z ^ 2 ∂sensNoise V

def sensAvg (a : Noise V) (f : Noise V → ℝ) (z : Noise V) : ℝ :=
  sensThermal a z (fun σ => f (gaugeNoise σ z))

def sensObs (a : Noise V) (f : Noise V → ℝ) : ℝ :=
  ∫ z, sensAvg a f z ∂sensNoise V

def sensFieldFun (p : Parameters) (ψ : ℝ → ℝ) (z : Noise V) : ℝ :=
  ∑ i : V, ψ (Real.sqrt p.γ * z (Sum.inl i))

def sensSiteTerm (p : Parameters) (K : Profile V) (ψ : ℝ → ℝ) (i : V) (z : Noise V) : ℝ :=
  ψ (Real.sqrt p.γ * z (Sum.inl i)) * sensMag (amplitudes p K) (Sum.inl i) z

end

def SensOdd (ψ : ℝ → ℝ) : Prop :=
  (∀ x, ψ (-x) = -ψ x) ∧ (∀ x y, |ψ x - ψ y| ≤ 2 * |x-y|)

def SensTest {V : Type} [Fintype V] [DecidableEq V] (L : ℝ) (f : Noise V → ℝ) : Prop :=
  0 ≤ L ∧ Continuous f ∧ f 0 = 0 ∧ lip L f

def SensSignsStatement : Prop :=
  ∀ (V : Type) (σ : Spin V) (j : Features V), |feature σ j| = 1

def SensWeightsStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V),
    (∀ σ, Continuous (fun z => spinWeight a z σ)) ∧
    ∀ z, (∀ σ, 0 ≤ spinWeight a z σ) ∧ (∑ σ, spinWeight a z σ) = 1 ∧
      ∀ (F : Spin V → ℝ) (M : ℝ), (∀ σ, |F σ| ≤ M) → |sensThermal a z F| ≤ M

def SensFiniteLawStatement : Prop :=
  SpinKernelStatement →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (a z : Noise V) (F : Spin V → ℝ),
      (∫ σ, F σ ∂(boltzmann (amplitudeEnergy a z)).toMeasure) = sensThermal a z F

def SensMomentsStatement : Prop :=
  ∀ (I : Type) [Fintype I],
    (∀ i : I, Integrable (fun z : I → ℝ => z i) (iid I).toMeasure) ∧
    Integrable (sqNorm (I := I)) (iid I).toMeasure

def SensRefreshStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (j : I),
    MeasurePreserving (fun y : (I → ℝ) × ℝ => Function.update y.1 j y.2)
      ((iid I).toMeasure.prod standard) (iid I).toMeasure

def SensSliceStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (j : I) (F : (I → ℝ) → ℝ),
    Measurable F → Integrable F (iid I).toMeasure →
    (∫ z, F z ∂(iid I).toMeasure) =
      ∫ z, ∫ x, F (Function.update z j x) ∂standard ∂(iid I).toMeasure

def SensSliceStepStatement : Prop :=
  SensRefreshStatement → SensSliceStatement

def SensMagRegularStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V) (j : Features V),
    Continuous (sensMag a j) ∧ (∀ z, |sensMag a j z| ≤ 1) ∧
    Integrable (fun z => sensMag a j z ^ 2) (sensNoise V) ∧
    Integrable (fun z => z j * sensMag a j z) (sensNoise V) ∧
    0 ≤ sensQ a j ∧ sensQ a j ≤ 1

def SensMagRegularStepStatement : Prop :=
  SensSignsStatement → SensWeightsStatement → SensMomentsStatement → SensMagRegularStatement

def SensAxisStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a z : Noise V) (j : Features V)
    (σ : Spin V) (x : ℝ),
    HasDerivAt (fun y => amplitudeEnergy a (Function.update z j y) σ) (a j * feature σ j) x

def SensQuotientStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : ℝ → Spin V → ℝ)
    (X F : Spin V → ℝ) (s : ℝ), (∀ σ, HasDerivAt (fun r => H r σ) (X σ) s) →
    let T := fun r (g : Spin V → ℝ) => ∑ σ, (Real.exp (H r σ) / partition (H r)) * g σ
    HasDerivAt (fun r => T r F) (T s (fun σ => F σ * X σ) - T s F * T s X) s

def SensMagDiffStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a z : Noise V) (j : Features V) (x : ℝ),
    HasDerivAt (fun y => sensMag a j (Function.update z j y))
      (a j * (1 - sensMag a j (Function.update z j x) ^ 2)) x

def SensMagDiffStepStatement : Prop :=
  SensAxisStatement → SensQuotientStatement → SensSignsStatement → SensWeightsStatement →
    SensMagDiffStatement

def SensScalarStatement : Prop :=
  GaussianStatement →
  ∀ (f : ℝ → ℝ) (c : ℝ), (∀ x, |f x| ≤ 1) →
    (∀ x, HasDerivAt f (c * (1 - f x ^ 2)) x) →
    (∫ x, x * f x ∂standard) = ∫ x, c * (1 - f x ^ 2) ∂standard

def SensIBPStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V) (j : Features V),
    (∫ z, z j * sensMag a j z ∂sensNoise V) = a j * (1 - sensQ a j)

def SensIBPStepStatement : Prop :=
  SensSliceStatement → SensMagRegularStatement → SensMagDiffStatement →
    SensScalarStatement → GaussianStatement → SensIBPStatement

def SensLinearIBPStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a w : Noise V),
    sensObs a (lin w) = ∑ j, w j * a j * (1 - sensQ a j)

def SensLinearIBPStepStatement : Prop :=
  SensMagRegularStatement → SensIBPStatement → SensLinearIBPStatement

def SensOddBoundStatement : Prop :=
  ∀ ψ : ℝ → ℝ, SensOdd ψ → Continuous ψ ∧ ψ 0 = 0 ∧ ∀ x, |ψ x| ≤ 2 * |x|

def SensSiteIntegrableStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (ψ : ℝ → ℝ), SensOdd ψ → ∀ i, Integrable (sensSiteTerm p K ψ i) (sensNoise V)

def SensSiteIntegrableStepStatement : Prop :=
  SensMomentsStatement → SensMagRegularStatement → SensOddBoundStatement →
    SensSiteIntegrableStatement

def SensExpandFieldStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V)
    (ψ : ℝ → ℝ), SensOdd ψ →
    oddField p K ψ = mean (fun i => ∫ z, sensSiteTerm p K ψ i z ∂sensNoise V) ∧
    oddField p K ψ = sensObs (amplitudes p K) (sensFieldFun p ψ) / Fintype.card V

def SensExpandPointStatement : Prop :=
  SensFiniteLawStatement → SpinKernelStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (ψ : ℝ → ℝ), SensOdd ψ → ∀ z,
    (∫ σ, mean (fun i => ψ (Real.sqrt p.γ * z (Sum.inl i)) * sign (σ i))
      ∂((profileKernel p K).realized z).toMeasure) =
      mean (fun i => sensSiteTerm p K ψ i z) ∧
    sensAvg (amplitudes p K) (sensFieldFun p ψ) z = ∑ i, sensSiteTerm p K ψ i z

def SensExpandFieldStepStatement : Prop :=
  SensExpandPointStatement → SensFiniteLawStatement → SpinKernelStatement →
    SensSiteIntegrableStatement → SensExpandFieldStatement

end Parisi
