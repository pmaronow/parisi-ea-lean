module
public import Parisi.Sensitivity.Statements.Basic
public import Parisi.Sensitivity.Statements.Targets

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Parisi
open Local Contracts

section
variable {V : Type}

def sensColumns (i : V) : Features (Outside i) ⊕ Outside i → Features V
  | .inl (.inl x) => .inl x.val
  | .inl (.inr e) => .inr ⟨e.val.map Subtype.val,
      fun h => e.property ((Sym2.isDiag_map Subtype.val_injective).mp h)⟩
  | .inr x => .inr ⟨s(i,x.val), fun h => x.property (Sym2.mk_isDiag_iff.mp h).symm⟩

def sensProject (i : V) (z : Noise V) : Noise (Outside i) × (Outside i → ℝ) :=
  (fun j => z (sensColumns i (.inl j)), fun j => z (sensColumns i (.inr j)))

variable [DecidableEq V]

def sensPin (p : Parameters) (i : V) (h : ℝ) (z : Noise V) : Noise V :=
  Function.update z (.inl i) (h / Real.sqrt p.γ)

variable [Fintype V]

def sensLog (p : Parameters) (K : Profile V) (i : V) (h : ℝ) (z : Noise V) : ℝ :=
  Real.log (partition (profileEnergy p K (sensPin p i h z)))

def sensDeletedLog (p : Parameters) (K : Profile V) (i : V) (a : Noise (Outside i)) : ℝ :=
  Real.log (partition (profileEnergy p (cavityProfile K i) a))

def sensRatio (p : Parameters) (K : Profile V) (i : V) (h : ℝ)
    (y : Noise (Outside i) × (Outside i → ℝ)) : ℝ :=
  Real.log (∫ τ, 2 * Real.cosh (h + incident p K i y.2 τ)
    ∂((deleteSite p K i).realized y.1).toMeasure)

def sensResponse (p : Parameters) (K : Profile V) (i : V) (h : ℝ) : ℝ :=
  ∫ z, sensMag (amplitudes p K) (.inl i) (sensPin p i h z) ∂sensNoise V

end

def SensColumnsStatement : Prop :=
  ∀ (V : Type) (i : V), Function.Injective (sensColumns i) ∧
    ∀ j : Features V, j ∈ Set.range (sensColumns i) ↔ j ≠ Sum.inl i

def SensColumnSumStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (i : V) (F : Features V → ℝ),
    (∑ j, F j) = F (.inl i) + (∑ j, F (sensColumns i (.inl j))) +
      ∑ j, F (sensColumns i (.inr j))

def SensColumnSumStepStatement : Prop :=
  SensColumnsStatement → SensColumnSumStatement

def SensRestrictStatement : Prop :=
  ∀ (A I : Type) (e : A → I), Function.Injective e →
    MeasurePreserving (fun z : I → ℝ => fun j => z (e j)) (iid I).toMeasure (iid A).toMeasure

def SensProjectionStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (i : V),
    MeasurePreserving (sensProject i) (sensNoise V)
      ((sensNoise (Outside i)).prod (iid (Outside i)).toMeasure)

def SensProjectionStepStatement : Prop :=
  SensColumnsStatement → SensRestrictStatement → SensProjectionStatement

def SensPinEnergyStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V), ValidProfile K →
    ∀ (i : V) (h : ℝ) (z : Noise V) (σ : Spin V),
    let τ : Spin (Outside i) := fun j => σ j.val
    profileEnergy p K (sensPin p i h z) σ =
      profileEnergy p (cavityProfile K i) (sensProject i z).1 τ +
        sign (σ i) * (h + incident p K i (sensProject i z).2 τ)

def SensPinEnergyStepStatement : Prop :=
  SensColumnSumStatement → SensPinEnergyStatement

def SensSplitPartitionStatement : Prop :=
  SensPinEnergyStatement →
    ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V), ValidProfile K →
      ∀ (i : V) (h : ℝ) (z : Noise V),
      partition (profileEnergy p K (sensPin p i h z)) =
        ∑ τ, Real.exp (profileEnergy p (cavityProfile K i) (sensProject i z).1 τ) *
          (2 * Real.cosh (h + incident p K i (sensProject i z).2 τ))

def SensRatioStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V), ValidProfile K →
    ∀ (i : V) (h : ℝ) (z : Noise V),
    sensRatio p K i h (sensProject i z) = sensLog p K i h z -
      sensDeletedLog p K i (sensProject i z).1

def SensRatioStepStatement : Prop :=
  SensPinEnergyStatement → SensSplitPartitionStatement → SensFiniteLawStatement →
    SpinKernelStatement → SensRatioStatement

def SensRatioMeasStatement : Prop :=
  SensFiniteLawStatement → SpinKernelStatement →
    ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V) (h : ℝ),
    Measurable (sensRatio p K i h) ∧ Measurable (sensDeletedLog p K i)

def SensPinDiffStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (i : V) (z : Noise V) (h : ℝ),
    HasDerivAt (fun x => sensLog p K i x z)
      (sensMag (amplitudes p K) (.inl i) (sensPin p i h z)) h

def SensPinDiffStepStatement : Prop :=
  SensAxisStatement → SpinKernelStatement → SensPinDiffStatement

def SensLogIntegrableStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V) (h : ℝ),
    Measurable (sensLog p K i h) ∧ Integrable (sensLog p K i h) (sensNoise V)

def SensLogIntegrableStepStatement : Prop :=
  SensPinDiffStatement → SensMagRegularStatement → SensMomentsStatement → SpinKernelStatement →
    SensLogIntegrableStatement

def SensFubiniStatement : Prop :=
  ∀ (X A B : Type) [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    (P : Law X) (Q : Law A) (R : Law B) (π : X → A × B)
    (L : X → ℝ) (k : A → ℝ) (g : A × B → ℝ),
    MeasurePreserving π P.toMeasure (Q.toMeasure.prod R.toMeasure) →
    Measurable k → Measurable g → Integrable L P.toMeasure → Integrable k Q.toMeasure →
    (∀ z, g (π z) = L z - k (π z).1) →
    Integrable g (Q.toMeasure.prod R.toMeasure) ∧
    (∫ a, ∫ b, g (a,b) ∂R.toMeasure ∂Q.toMeasure) =
      (∫ z, L z ∂P.toMeasure) - ∫ a, k a ∂Q.toMeasure

def SensLogFormulaStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V), ValidProfile K →
    ∀ (i : V) (h : ℝ), siteI p K i h =
      (∫ z, sensLog p K i h z ∂sensNoise V) -
        ∫ a, sensDeletedLog p K i a ∂sensNoise (Outside i)

def SensResponseStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V), ValidProfile K →
    ∀ (i : V) (h : ℝ), HasDerivAt (siteI p K i) (sensResponse p K i h) h

def SensResponseStepStatement : Prop :=
  SensLogFormulaStatement → SensPinDiffStatement → SensMagRegularStatement →
    SensLogIntegrableStatement → SensResponseStatement

def SensFieldLawStatement : Prop :=
  ∀ p : Parameters, MeasurePreserving (fun x => Real.sqrt p.γ * x)
    standard (gaussianReal 0 p.γ.toNNReal)

def SensResponseMeasStatement : Prop :=
  SensMagRegularStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    Measurable (sensResponse p K i) ∧ ∀ h, |sensResponse p K i h| ≤ 1

def SensResponseIntStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (ψ : ℝ → ℝ), SensOdd ψ → ∀ i,
    Integrable (fun h => ψ h * sensResponse p K i h) (gaussianReal 0 p.γ.toNNReal)

def SensResponseIntStepStatement : Prop :=
  SensMagRegularStatement → SensResponseMeasStatement → SensOddBoundStatement →
    SensResponseIntStatement

def SensRecombineStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (ψ : ℝ → ℝ), SensOdd ψ → ∀ i,
    (∫ z, sensSiteTerm p K ψ i z ∂sensNoise V) =
      atField p (fun h => ψ h * sensResponse p K i h)

def SensRecombineStepStatement : Prop :=
  SensRefreshStatement → SensSiteIntegrableStatement → SensFieldLawStatement →
    SensMagRegularStatement → SensResponseMeasStatement → SensOddBoundStatement →
    SensRecombineStatement

def SensMeanResponseStatement : Prop :=
  SensResponseStatement → SensResponseIntStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V),
    ValidProfile K → ∀ ψ : ℝ → ℝ, SensOdd ψ →
    atField p (fun h => ψ h * deriv (barI p K) h) =
      mean (fun i => atField p (fun h => ψ h * sensResponse p K i h))

end Parisi
