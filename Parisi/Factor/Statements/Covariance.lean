module
public import Parisi.Factor.Statements.Transfer

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local

def faTheta {V : Type} (c : V → ℝ) : Spin V := fun i => faChoose (c i)

def faCenteringStatement : Prop :=
  ∀ (Ω Y : Type) [MeasurableSpace Ω] [MeasurableSpace Y] (Q : Law Ω) (P : Law Y)
    (X : Ω → Y) (f : Ω → ℝ) (g : Y → ℝ), MeasurePreserving X Q.toMeasure P.toMeasure →
    faBounded f → Integrable f Q.toMeasure → Integrable g P.toMeasure →
    Integrable (fun ω => f ω * (g (X ω) - ∫ y, g y ∂P.toMeasure)) Q.toMeasure ∧
    (∫ ω, (f ω - ∫ η, f η ∂Q.toMeasure) * g (X ω) ∂Q.toMeasure) =
      ∫ ω, f ω * (g (X ω) - ∫ y, g y ∂P.toMeasure) ∂Q.toMeasure

def faSignedSumStatement : Prop :=
  ∀ (V Ω : Type) [Fintype V] [MeasurableSpace Ω] (Q : Law Ω) (c : V → ℝ) (h : V → Ω → ℝ),
    (∀ i, Integrable (h i) Q.toMeasure ∧ c i = ∫ ω, h i ω ∂Q.toMeasure) →
    Integrable (fun ω => ∑ i, sign (faTheta c i) * h i ω) Q.toMeasure ∧
    (∑ i, |c i|) = ∫ ω, ∑ i, sign (faTheta c i) * h i ω ∂Q.toMeasure

def faLinCenterStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : Law (Noise V))
    (W : Noise V → V → ℝ), faRegular P W → ∀ (a : V → ℝ) (x : Noise V),
    (∑ i, a i * (W x i - ∫ z, W z i ∂P.toMeasure)) =
      lin a (W x) - ∫ z, lin a (W z) ∂P.toMeasure

def faPathBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (K : Profile V) (F : Test n)
    (θ : Spin V) (P : Law (Noise V)) (W : Noise V → V → ℝ), faRegular P W →
    ∀ ω : FaSample V,
    (∑ i, sign (θ i) * (faValue K F i ω.2 * (W (faX ω) i - ∫ z, W z i ∂P.toMeasure))) ≤
      faPeak P (faCoeff K F θ) W (faX ω)

def faDominateStatement : Prop :=
  ∀ (Ω Y : Type) [MeasurableSpace Ω] [MeasurableSpace Y] (Q : Law Ω) (P : Law Y)
    (X : Ω → Y) (f : Ω → ℝ) (g : Y → ℝ), MeasurePreserving X Q.toMeasure P.toMeasure →
    Integrable f Q.toMeasure → Integrable g P.toMeasure → (∀ ω, f ω ≤ g (X ω)) →
    (∫ ω, f ω ∂Q.toMeasure) ≤ ∫ y, g y ∂P.toMeasure

def faCovMaxStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (n : ℕ)
    (K : Profile V) (F : Test n) (Q : Law (FaSample V)) (P : Law (Noise V))
    (W : Noise V → V → ℝ), faCoupled p K Q P → faSpinData p K F Q → faRegular P W →
    let θ := faTheta (faRealCov Q K F W)
    Integrable (faPeak P (faCoeff K F θ) W) P.toMeasure →
    (∑ i, |faRealCov Q K F W i|) ≤ ∫ x, faPeak P (faCoeff K F θ) W x ∂P.toMeasure

end Parisi
