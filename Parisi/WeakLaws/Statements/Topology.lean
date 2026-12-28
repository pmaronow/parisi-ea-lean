module
public import Parisi.Core.Limits

@[expose] public section
noncomputable section
open MeasureTheory TopologicalSpace Filter Set Topology
namespace Parisi

def wlLawBorelStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MetrizableSpace X] [CompactSpace X], BorelSpace (Law X)

def wlCompactStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MetrizableSpace X] [CompactSpace X], BorelSpace (Law X) ∧
      ∀ (P : Dim → Law X) (Q : Law X), WeakTests P Q ↔ Tendsto P atTop (𝓝 Q)

def wlOpenMassStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MetrizableSpace X] [CompactSpace X] (O : Set X), IsOpen O →
      ∀ c : ℝ, IsOpen {G : Law X | c < G.toMeasure.real O}

def wlPortStatement : Prop :=
  ∀ k (P : Dim → Law (Fin k → Law Signed)) (Q : Law (Fin k → Law Signed)),
    WeakTests P Q → ∀ O, IsOpen O → ∀ t : ℝ, t < Q.toMeasure.real O →
      ∀ᶠ d in atTop, t ≤ (P d).toMeasure.real O

def wlIntervalStatement : Prop :=
  ∀ I : Set ℝ, IsOpen I → ∀ c : ℝ, IsOpen {G : Law Signed |
    c < G.toMeasure.real {x | x.val ∈ I}}

def wlClamp (x : Signed) : UnitQ := projIcc 0 1 zero_le_one x.val

def wlRetractStatement : Prop :=
  Continuous embed ∧ Measurable embed ∧ Continuous wlClamp ∧ Measurable wlClamp ∧
    Function.LeftInverse (fun G : Law Signed => G.map wlClamp) onSigned

def wlSignedStatement : Prop :=
  Continuous onSigned ∧ Function.Injective onSigned

def wlTopologyStatement : Prop :=
  wlCompactStatement ∧ wlPortStatement ∧ wlIntervalStatement ∧ wlSignedStatement

end Parisi
