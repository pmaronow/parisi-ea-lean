module
public import Parisi.Profile.Statements.Columns

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts

variable {V : Type} [Fintype V] [DecidableEq V]

def profileCosh (p : Parameters) (K : Profile V) (i : V) (h : ℝ) (e : ProfileEnv i) : ℝ :=
  ∫ τ, 2 * Real.cosh (h + incident p K i e.2 τ) ∂((deleteSite p K i).realized e.1).toMeasure

def profileLogZ (p : Parameters) (K : Profile V) (z : Noise V) : ℝ :=
  Real.log (partition (profileEnergy p K z))

def profileIncidentContinuousStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    Continuous (fun x : (Outside i → ℝ) × Spin (Outside i) => incident p K i x.1 x.2)

def profileParametricMeanStatement : Prop :=
  ∀ (A T : Type) [MeasurableSpace A] [MeasurableSpace T] [Fintype T]
    [MeasurableSingletonClass T] (G : A → Law T) (f : A → T → ℝ),
    Measurable G → (∀ τ, Measurable (fun a => f a τ)) →
    Measurable (fun a => ∫ τ, f a τ ∂(G a).toMeasure)

def profileCoshMeasStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    Measurable (fun x : ℝ × ProfileEnv i => profileCosh p K i x.1 x.2)

def profileSpinSumStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (i : V), Function.Bijective (profileExtend i) →
    ∀ (H : Spin V → ℝ) (D Y : Spin (Outside i) → ℝ),
    (∀ τ b, H (profileExtend i (τ,b)) = D τ + sign b * Y τ) →
    partition H = ∑ τ, Real.exp (D τ) * (2 * Real.cosh (Y τ))

def profileLogRatioStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D Y : Spin V → ℝ) (Z : ℝ),
    0 < partition D → 0 < Z →
    (∀ τ, (boltzmann D).toMeasure.real {τ} = Real.exp (D τ) / partition D) →
    Z = (∑ τ, Real.exp (D τ) * (2 * Real.cosh (Y τ))) →
    Real.log Z - Real.log (partition D) =
      Real.log (∫ τ, 2 * Real.cosh (Y τ) ∂(boltzmann D).toMeasure)

def profileLogChangeStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    ValidProfile K → ∀ z,
    profileLogZ p K z - profileLogZ p (cavityProfile K i) (profileRead p i z).2.1 =
      Real.log (profileCosh p K i (profileRead p i z).1 (profileRead p i z).2)

def profileEmptyEnergyStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    IsEmpty V → ∀ z σ, profileEnergy p K z σ = 0

def profilePressureMassStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    (∫ z, profileLogZ p K z ∂(iid (Features V)).toMeasure) = Fintype.card V * pressure p K

def profileDeletedReadStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (i : V),
    MeasurePreserving (fun z => (profileRead p i z).2.1)
      (iid (Features V)).toMeasure (iid (Features (Outside i))).toMeasure

def profilePullbackGapStatement : Prop :=
  ∀ (Z A X : Type) [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure Z) (ν : Measure A) (ρ : Measure X) (a : Z → A) (x : Z → X)
    (L : Z → ℝ) (D : A → ℝ) (F : X → ℝ),
    MeasurePreserving a μ ν → MeasurePreserving x μ ρ →
    Integrable L μ → Integrable D ν → Measurable F → (∀ z, L z - D (a z) = F (x z)) →
    Integrable F ρ ∧ (∫ z, L z ∂μ) - (∫ y, D y ∂ν) = ∫ y, F y ∂ρ

def profileIntegratedGapStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    ValidProfile K →
    let F := fun x : ℝ × ProfileEnv i => Real.log (profileCosh p K i x.1 x.2)
    let ρ := (gaussianReal 0 p.γ.toNNReal).prod (profileEnvMeasure i)
    Integrable F ρ ∧
    Fintype.card V * pressure p K - Fintype.card (Outside i) * pressure p (cavityProfile K i) =
      ∫ x, F x ∂ρ

def profileNestedIntegralStatement : Prop :=
  ∀ (H A B : Type) [MeasurableSpace H] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure H) (ν : Measure A) (ρ : Measure B) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (F : H × A × B → ℝ),
    Integrable F (μ.prod (ν.prod ρ)) →
    Integrable (fun h => ∫ a, ∫ b, F (h,a,b) ∂ρ ∂ν) μ ∧
    (∫ x, F x ∂μ.prod (ν.prod ρ)) = ∫ h, ∫ a, ∫ b, F (h,a,b) ∂ρ ∂ν ∂μ

def profileAdditionStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    ValidProfile K → Integrable (siteI p K i) (gaussianReal 0 p.γ.toNNReal) ∧
    Fintype.card V * pressure p K -
      Fintype.card (Outside i) * pressure p (cavityProfile K i) = atField p (siteI p K i)

end Parisi
