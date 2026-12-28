module
public import Parisi.FiniteRecursion.Statements.Identification
public import Parisi.FiniteRecursion.Statements.Tail

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

def CavityContinuousStatement : Prop :=
  ∀ (p : Parameters) (h : ℝ), Continuous (fun ν => cavityI p (rpc ν) h)

def ExtensionUniqueStatement : Prop :=
  AtomicApproximationStatement → ∀ (p : Parameters) (F G : OrderLaw → ℝ → ℝ),
    ExtendsRecursion p F → ExtendsRecursion p G → F = G

def CavityIdentityStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw), cavityI p (rpc ν) = initialValue p ν

def IdentificationStatement : Prop :=
  ∀ p : Parameters,
    ExtendsRecursion p (phi p) ∧ (∀ F, ExtendsRecursion p F → F = phi p) ∧
    ∀ ν : OrderLaw, cavityI p (rpc ν) = phi p ν

def MomentContinuousStatement : Prop :=
  Continuous (fun ν => moment ν 1)

def ClosedTailStatement : Prop :=
  AtomicApproximationStatement → CavityContinuousStatement → MomentContinuousStatement →
  AtomicTailStatement →
  ∀ (p : Parameters) (ν : OrderLaw) (h : ℝ),
    cavityI p (rpc ν) h - h - p.t / 2 * (1 - moment ν 1) ∈ Icc 0 (Real.exp (2*p.t - 2*h))

def TailStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (h : ℝ),
    phi p ν h - |h| - p.t / 2 * (1 - moment ν 1) ∈ Icc 0 (Real.exp (2*p.t - 2*|h|))

def fieldBound (p : Parameters) (h : ℝ) := Real.log 2 + |h| + p.t / 2
def field (p : Parameters) := gaussianReal 0 p.γ.toNNReal
def fieldAverage (p : Parameters) (ν : OrderLaw) := ∫ h, phi p ν h ∂field p

def FieldDominationStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw),
    Continuous (phi p ν) ∧ ∀ h, ‖phi p ν h‖ ≤ fieldBound p h

def BoundIntegrableStatement : Prop :=
  ∀ p : Parameters, Integrable (fieldBound p) (field p)

def FieldContinuityStatement : Prop :=
  ∀ p : Parameters, (∀ ν, Integrable (phi p ν) (field p)) ∧ Continuous (fieldAverage p)

def FunctionalContinuityStatement : Prop :=
  ∀ p : Parameters, Continuous (functional p)

end Parisi.FiniteRecursion
