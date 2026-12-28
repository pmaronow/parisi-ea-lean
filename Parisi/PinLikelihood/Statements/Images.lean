module
public import Parisi.PinLikelihood.Statements.Rows

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial Local

def plSameLaw {I J K : Type} (f : (I → ℝ) → K → ℝ) (g : (J → ℝ) → K → ℝ) : Prop :=
  Measurable f ∧ Measurable g ∧
    (iid I).toMeasure.map f = (iid J).toMeasure.map g

def plMatchStatement : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    (A : K → I → ℝ) (D : K → J → ℝ)
    (f : (I → ℝ) → K → ℝ) (g : (J → ℝ) → K → ℝ),
    (∀ i j, lin (A i) (A j) = lin (D i) (D j)) →
    (∀ z i, lin (A i) z = f z i) → (∀ z i, lin (D i) z = g z i) →
    plSameLaw f g

def plUnit {I : Type} (i : I) : I → ℝ := fun j => if j = i then 1 else 0

def plLinRulesStatement : Prop :=
  ∀ (I : Type) [Fintype I] (i : I) (x y z : I → ℝ) (a : ℝ),
    lin (plUnit i) x = x i ∧ lin x (plUnit i) = x i ∧
    lin (x + y) z = lin x z + lin y z ∧ lin z (x + y) = lin z x + lin z y ∧
    lin (a • x) z = a * lin x z ∧ lin z (a • x) = a * lin z x

abbrev plTwin (V : Type) := V ⊕ V

variable {d : Dim} {L : Side}

def plJoint (p : Parameters) (B : Finset (Torus d L)) (z : Noise (Torus d L)) :
    plTwin (Torus d L) → ℝ :=
  Sum.elim (fun y => z (.inl y)) (fun y => plShift p B y z)

def plFresh (p : Parameters) (B : Finset (Torus d L)) (z : plTwin (Torus d L) → ℝ) :
    plTwin (Torus d L) → ℝ :=
  Sum.elim (fun y => z (.inl y)) (fun y => Real.sqrt (plV p B y) * z (.inr y))

def plJointRows (p : Parameters) (B : Finset (Torus d L)) :
    plTwin (Torus d L) → Noise (Torus d L) :=
  Sum.elim (fun y => plUnit (.inl y)) (plRow p B)

def plFreshRows (p : Parameters) (B : Finset (Torus d L)) :
    plTwin (Torus d L) → plTwin (Torus d L) → ℝ :=
  Sum.elim (fun y => plUnit (.inl y)) (fun y => Real.sqrt (plV p B y) • plUnit (.inr y))

def plPairRowsEvalStatement : Prop :=
  plLinRulesStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    (∀ z i, lin (plJointRows p B i) z = plJoint p B z i) ∧
    (∀ z i, lin (plFreshRows p B i) z = plFresh p B z i)

def plPairGramStatement : Prop :=
  plLinRulesStatement → plRowGramStatement → plVarianceNonnegStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) i j,
    lin (plJointRows p B i) (plJointRows p B j) =
      lin (plFreshRows p B i) (plFreshRows p B j)

def plPairLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    plSameLaw (plJoint p B) (plFresh p B)

def plKeep (B : Finset (Torus d L)) (e : Edge (Torus d L)) : ℝ :=
  if Sum.inr e ∈ incident B then 0 else 1

def plClean (B : Finset (Torus d L)) (z : Noise (Torus d L)) (e : Edge (Torus d L)) : ℝ :=
  plKeep B e * z (.inr e)

def plT (p : Parameters) (B : Finset (Torus d L)) (z : Noise (Torus d L)) :
    Noise (Torus d L) :=
  Sum.elim (fun y => z (.inl y) + (Real.sqrt p.γ)⁻¹ * plShift p B y z) (plClean B z)

def plR (p : Parameters) (B : Finset (Torus d L)) (z : Noise (Torus d L)) :
    Noise (Torus d L) :=
  Sum.elim (fun y => (plSlope p.γ (plV p B y))⁻¹ * z (.inl y)) (plClean B z)

def plTRows (p : Parameters) (B : Finset (Torus d L)) :
    Features (Torus d L) → Noise (Torus d L) :=
  Sum.elim (fun y => plUnit (.inl y) + (Real.sqrt p.γ)⁻¹ • plRow p B y)
    (fun e => plKeep B e • plUnit (.inr e))

def plRRows (p : Parameters) (B : Finset (Torus d L)) :
    Features (Torus d L) → Noise (Torus d L) :=
  Sum.elim (fun y => (plSlope p.γ (plV p B y))⁻¹ • plUnit (.inl y))
    (fun e => plKeep B e • plUnit (.inr e))

def plNoiseEvalStatement : Prop :=
  plLinRulesStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    (∀ z i, lin (plTRows p B i) z = plT p B z i) ∧
    (∀ z i, lin (plRRows p B i) z = plR p B z i)

def plFieldGramStatement : Prop :=
  plLinRulesStatement → plRowGramStatement → plVarianceNonnegStatement → plScalesStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) y w,
    lin (plTRows p B (.inl y)) (plTRows p B (.inl w)) =
      lin (plRRows p B (.inl y)) (plRRows p B (.inl w))

def plMixedGramStatement : Prop :=
  plLinRulesStatement → plRowSupportStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) y e,
    lin (plTRows p B (.inl y)) (plTRows p B (.inr e)) =
      lin (plRRows p B (.inl y)) (plRRows p B (.inr e))

def plNoiseLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    plSameLaw (plT p B) (plR p B)

end Parisi
