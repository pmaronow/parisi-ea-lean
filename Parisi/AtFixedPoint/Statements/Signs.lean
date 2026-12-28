module
public import Parisi.AtFixedPoint.Statements.Root

@[expose] public section
open MeasureTheory
namespace Parisi.AtFixedPoint

def NormalizedAverageAdapterStatement : Prop :=
  FieldAverageStatement → ∀ p : Parameters,
    Antitone (fun s : UnitQ =>
      (∫ z, Real.tanh (fieldAt p s z) ^ 2 ∂standard) / (p.γ + p.t * s.val))

def StrictRatioStatement : Prop :=
  ∀ p : Parameters, StrictMono (fun s : UnitQ => s.val / (p.γ + p.t * s.val))

def RootSignsStatement : Prop :=
  ∀ (p : Parameters) (q : UnitQ), IsFixed p q → ∀ s : UnitQ,
    (s < q → s.val < ∫ z, Real.tanh (fieldAt p s z) ^ 2 ∂standard) ∧
    (q < s → (∫ z, Real.tanh (fieldAt p s z) ^ 2 ∂standard) < s.val)

end Parisi.AtFixedPoint
