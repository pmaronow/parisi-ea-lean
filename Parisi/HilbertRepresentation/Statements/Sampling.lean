module
public import Parisi.Model.Public
public import Parisi.Vendor.DS.OverlapPaper.DSHilbertCoordinates
public import Parisi.Vendor.DS.OverlapPaper.DSConditionalSamplingTransport

@[expose] public section
noncomputable section
open MeasureTheory OverlapPaper
open scoped RealInnerProductSpace
namespace Parisi

def hrInclude (x : DSNormBall) : Hilbert := x.val

def hrLift (g : Law DSNormBall) : Law Hilbert := g.map hrInclude

def hrDirecting (Λ : Law (Law DSNormBall)) : Law (Law Hilbert) := Λ.map hrLift

def hrJointLift : Law DSNormBall × (ℕ → DSNormBall) → Law Hilbert × (ℕ → Hilbert) :=
  Prod.map hrLift (fun x i => hrInclude (x i))

def hrGram (v : ℕ → Hilbert) (i j : ℕ) : ℝ := if i = j then 1 else ⟪v i, v j⟫

def hrKernel (G : Law Hilbert) : Measure (ℕ → ℕ → ℝ) := (replicas G).toMeasure.map hrGram

def hrBallSample (p : Law DSNormBall × (ℕ → DSNormBall)) : ℕ → ℕ → ℝ :=
  hrGram (hrJointLift p).2

def HrLiftStatement : Prop :=
  Measurable hrInclude ∧ Measurable hrLift ∧ Measurable hrDirecting

def HrSupportStatement : Prop :=
  Measurable hrInclude → Measurable hrLift → ∀ Λ : Law (Law DSNormBall),
    ∀ᵐ G ∂(hrDirecting Λ).toMeasure, ∀ᵐ v ∂G.toMeasure, ‖v‖ ≤ 1

def HrJointStatement : Prop :=
  Measurable hrJointLift ∧ ∀ Λ : Law (Law DSNormBall),
    (randomSamplingLaw Λ.toMeasure).map hrJointLift =
      randomSamplingLaw (hrDirecting Λ).toMeasure

def HrGramMapStatement : Prop := Measurable hrGram

def HrKernelStatement : Prop :=
  Measurable (replicas (X := Hilbert)) → Measurable hrKernel

def HrBindStatement : Prop :=
  Measurable hrGram → Measurable hrKernel → ∀ D : Law (Law Hilbert),
    D.toMeasure.bind hrKernel =
      (randomSamplingLaw D.toMeasure).map (fun p => hrGram p.2)

def HrTransportStatement : Prop :=
  Measurable hrBallSample ∧ ∀ Λ : Law (Law DSNormBall),
    (randomSamplingLaw (hrDirecting Λ).toMeasure).map (fun p => hrGram p.2) =
      (randomSamplingLaw Λ.toMeasure).map hrBallSample

def HrSamplingStatement : Prop :=
  Measurable (replicas (X := Hilbert)) →
    Measurable hrDirecting ∧ Measurable hrKernel ∧ Measurable hrBallSample ∧
    ∀ Λ : Law (Law DSNormBall),
      (∀ᵐ G ∂(hrDirecting Λ).toMeasure, ∀ᵐ v ∂G.toMeasure, ‖v‖ ≤ 1) ∧
      (hrDirecting Λ).toMeasure.bind hrKernel =
        (randomSamplingLaw Λ.toMeasure).map hrBallSample

end Parisi
