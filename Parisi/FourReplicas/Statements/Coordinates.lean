module
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Main

def FourSignedPowerStatement : Prop :=
  Measurable embed ∧ ∀ (ν : OrderLaw) (j : ℕ),
    Integrable (fun x : Signed => x.val ^ j) (onSigned ν).toMeasure ∧
    Integrable (fun q : UnitQ => q.val ^ j) ν.toMeasure ∧
    (∫ x, x.val ^ j ∂(onSigned ν).toMeasure) = moment ν j

def FourSignedStatement : Prop :=
  ∀ ν : OrderLaw,
    (∫ x, x.val ∂(onSigned ν).toMeasure) = moment ν 1 ∧
    (∫ x, x.val ^ 2 ∂(onSigned ν).toMeasure) = moment ν 2 ∧
    varOf (onSigned ν) Subtype.val = moment ν 2 - moment ν 1 ^ 2

def FourIdentityStatement : Prop :=
  ∀ (ν : OrderLaw) (Λ : Law Arr), FourMoments ν Λ →
    pairMoment Λ .same = moment ν 2 ∧
    pairMoment Λ .share = (moment ν 2 + moment ν 1 ^ 2) / 2 ∧
    pairMoment Λ .separate = (moment ν 2 + 2 * moment ν 1 ^ 2) / 3 ∧
    varOf (onSigned ν) Subtype.val = moment ν 2 - moment ν 1 ^ 2

end Parisi
