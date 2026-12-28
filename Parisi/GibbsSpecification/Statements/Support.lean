module
public import Parisi.GibbsSpecification.Statements.Lift

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Main

def GSFixedLimitStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d) (A B : Finset (Lattice d))
    (s : Spin A) (t : Spin B), Disjoint A B →
    ∀ᵐ z ∂P.val.toMeasure, DLRResidual p A s (cylinder B t) z = 0

def GSCylinderAdapterStatement : Prop :=
  GSAdmissibleStatement → GSJointMapsStatement → GSLiftStatement →
    GSCylinderStatement → GSProbeStatement → GSResidualStatement → GSFixedLimitStatement

def GSSimultaneousStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d), ∀ᵐ z ∂P.val.toMeasure,
    ∀ (A B : Finset (Lattice d)) (s : Spin A) (t : Spin B), Disjoint A B →
      DLRResidual p A s (cylinder B t) z = 0

def GSGibbsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d), ∀ᵐ z ∂P.val.toMeasure, IsGibbs p z

def GSSupportAdapterStatement : Prop :=
  GSAdmissibleStatement → GSJointMapsStatement → GSLiftStatement →
    GSCylinderStatement → GSResidualStatement → GSGibbsStatement

def GSWindowTestStatement : Prop :=
  (∀ (p : Parameters) (d : Dim) (A B : Finset (Lattice d)) (s : Spin A) (t : Spin B),
    Disjoint A B →
    let R := DLRResidual p A s (cylinder B t)
    Continuous R ∧ (∀ z, |R z| ≤ 1) ∧
    (∀ᶠ L : Side in atTop, ∀ ω : Disorder d (Torus d L),
      R (ω ∘ reduceSide L, (gibbs p ω).map fun σ => σ ∘ reduceSide L) = 0) ∧
    ∀ P : Periodic p d, Integrable (fun z => R z ^ 2) P.val.toMeasure ∧
      (∫ z, R z ^ 2 ∂P.val.toMeasure) = 0) ∧
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d), ∀ᵐ z ∂P.val.toMeasure,
    (∀ (A B : Finset (Lattice d)) (s : Spin A) (t : Spin B),
      Disjoint A B → DLRResidual p A s (cylinder B t) z = 0) ∧ IsGibbs p z

end Parisi
