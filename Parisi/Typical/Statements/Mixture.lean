module
public import Parisi.Typical.Statements.Tests
public import Parisi.Cascade.Interface

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
namespace Parisi
open Local Contracts

namespace Typical

def clamp (x : ℝ) : UnitQ := Set.projIcc 0 1 zero_le_one x

def marginal {c : ℝ} (R : Overlaps c) : UnitQ := clamp (R 0 1).val

def parameter (C : Radius) (x : Cloud C) : OrderLaw := x.2.map marginal

def pair (C : Radius) (ν : OrderLaw) : Cloud C := (enclosed C ν, enclosed C ν)

end Typical
open Typical

def TypicalOnSupportStatement : Prop :=
  RegressionStatement → ProfileStatement → WeakLawsStatement → CascadeClassificationStatement →
    ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Θ : Law (Cloud C)),
    regular C D → limit p C D Θ → ∀ x ∈ Θ.toMeasure.support, ∃ ν, x = pair C ν

def TypicalParameterStatement : Prop :=
  ∀ C : Radius, Continuous (marginal (c := C.val)) ∧ Continuous (parameter C)

def TypicalPairStatement : Prop :=
  CascadeClassificationStatement → ∀ C : Radius, Continuous (pair C)

def TypicalClampMapStatement : Prop :=
  ∀ (C : Radius) (P : Law Arr), Continuous (enclose C) →
    (∀ R : Arr, ∀ i j, (enclose C R i j).val = (R i j).val) →
    Continuous (marginal (c := C.val)) →
    (P.map (enclose C)).map marginal =
      (P.map (fun R => R 0 1)).map (fun z : Signed => clamp z.val)

def TypicalUndoEmbedStatement : Prop :=
  ∀ ν : OrderLaw, (onSigned ν).map (fun z : Signed => clamp z.val) = ν

def TypicalRecoverStatement : Prop :=
  CascadeClassificationStatement → ∀ (C : Radius) (ν : OrderLaw),
    parameter C (pair C ν) = ν

def TypicalInverseStatement : Prop :=
  RegressionStatement → ProfileStatement → WeakLawsStatement → CascadeClassificationStatement →
    ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Θ : Law (Cloud C)),
    regular C D → limit p C D Θ → ∀ x ∈ Θ.toMeasure.support, pair C (parameter C x) = x

def TypicalTransportStatement : Prop :=
  ∀ (C : Radius) (Θ : Law (Cloud C)), BorelSpace (Cloud C) → CompactSpace (Cloud C) →
    SecondCountableTopology (Cloud C) → BorelSpace OrderLaw →
    Continuous (parameter C) → Continuous (pair C) →
    (∀ x ∈ Θ.toMeasure.support, pair C (parameter C x) = x) →
    ∀ f : C(Cloud C, ℝ),
      (∫ x, f x ∂Θ.toMeasure) = ∫ ν, f (pair C ν) ∂(Θ.map (parameter C)).toMeasure

def TypicalMixtureStatement : Prop :=
  RegressionStatement → ProfileStatement → WeakLawsStatement → CascadeClassificationStatement →
    ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Θ : Law (Cloud C)),
    regular C D → limit p C D Θ →
    ∃ Y : Law OrderLaw, ∀ f : C(Cloud C, ℝ),
      (∫ x, f x ∂Θ.toMeasure) = ∫ ν, f (pair C ν) ∂Y.toMeasure

def TypicalRegularSubseqStatement : Prop :=
  ∀ (C : Radius) (D : ℕ → System) (k : ℕ → ℕ),
    regular C D → StrictMono k → regular C (D ∘ k)

end Parisi
