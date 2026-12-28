module
public import Parisi.NearFull.Statements.Factor

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

def nfTransportStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (f : X → Y) (g : Y → ℝ), MeasurePreserving f μ ν → Integrable g ν →
    Integrable (fun x => g (f x)) μ ∧ (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν

def nfLogZ {V : Type} [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (z : Noise V) : ℝ := Real.log (partition (profileEnergy p K z))

def nfTotal {V : Type} [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V) : ℝ :=
  Fintype.card V * pressure p K

def nfTotalStatement : Prop :=
  SpinKernelStatement → ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    nfTotal p K = ∫ z, nfLogZ p K z ∂(iid (Features V)).toMeasure

def nfLogSumStatement : Prop :=
  SpinKernelStatement →
  ∀ (p : Parameters) (U W V : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : U ⊕ W ≃ V) (A : Profile U) (B : Profile V),
    (∀ z, partition (profileEnergy p B z) =
      partition (profileEnergy p A (nfNoise (nfLeft e) z)) *
      partition (profileEnergy p (0 : Profile W) (nfNoise (nfRight e) z))) →
    Integrable (fun z => nfLogZ p A (nfNoise (nfLeft e) z)) (iid (Features V)).toMeasure →
    Integrable (fun z => nfLogZ p (0 : Profile W) (nfNoise (nfRight e) z))
      (iid (Features V)).toMeasure →
    (∫ z, nfLogZ p B z ∂(iid (Features V)).toMeasure) =
      (∫ z, nfLogZ p A (nfNoise (nfLeft e) z) ∂(iid (Features V)).toMeasure) +
      ∫ z, nfLogZ p (0 : Profile W) (nfNoise (nfRight e) z) ∂(iid (Features V)).toMeasure

def nfFreeStatement : Prop :=
  SpinKernelStatement →
  ∀ (p : Parameters) (U W V : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : U ⊕ W ≃ V) (A : Profile U) (B : Profile V),
    nfBlock e A B → nfTotal p B = nfTotal p A + nfTotal p (0 : Profile W)

def nfMarginalStatement : Prop :=
  ∀ (U W V : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : U ⊕ W ≃ V) (H : Spin V → ℝ) (F : Spin U → ℝ)
    (G : Spin W → ℝ), nfProduct e H F G → ∀ i j : U,
    twoPoint (boltzmann H) (nfLeft e i) (nfLeft e j) = twoPoint (boltzmann F) i j

def nfPairTestStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (i j : V),
    Measurable (fun G : Law (Spin V) => twoPoint G i j ^ 2) ∧
    ∀ P : Ensemble V, Integrable (fun G => twoPoint G i j ^ 2) P.toMeasure

def nfRealPair {V : Type} [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (i j : V) (z : Noise V) : ℝ := twoPoint ((profileKernel p K).realized z) i j ^ 2

def nfPairNoiseStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i j : V),
    Measurable (profileKernel p K).realized →
    Measurable (fun G : Law (Spin V) => twoPoint G i j ^ 2) →
    Integrable (fun G => twoPoint G i j ^ 2) (profileEnsemble p K).toMeasure →
    Integrable (nfRealPair p K i j) (iid (Features V)).toMeasure ∧
    pairQ p K i j = ∫ z, nfRealPair p K i j z ∂(iid (Features V)).toMeasure

def nfPairStatement : Prop :=
  SpinKernelStatement →
  ∀ (p : Parameters) (U W V : Type) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : U ⊕ W ≃ V) (A : Profile U) (B : Profile V),
    nfBlock e A B → ∀ i j, pairQ p B (nfLeft e i) (nfLeft e j) = pairQ p A i j

def nfDeleteStatement : Prop :=
  ∀ (U W V : Type) (e : U ⊕ W ≃ V) (A : Profile U) (B : Profile V), nfBlock e A B →
    ∀ i : U, ∃ d : Outside i ⊕ W ≃ Outside (nfLeft e i),
      nfBlock d (cavityProfile A i) (cavityProfile B (nfLeft e i))

def nfSubsetStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (K : Profile V) (α : ℝ) (s : Finset V),
    ∃ e : (↥s ⊕ {i : V // i ∉ s}) ≃ V, (∀ i : s, nfLeft e i = i.val) ∧
      nfBlock e (retained K α s) (restored K α s)

end Parisi
