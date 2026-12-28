module
public import Parisi.Guerra.Statements.Coordinates
public import Parisi.Cascade.Data
public import Parisi.Local.Analysis
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Cascade

def guerraLogZ {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (x : GuerraSamples V) : ℝ :=
  Real.log (partition (guerraEnergy p x))

def guerraBound {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (x : GuerraSamples V) : ℝ :=
  Real.sqrt (p.t / Fintype.card V) * (∑ e, |x.2 e|) + ∑ i, |x.1 i|

def GuerraEnergyBoundStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (x : GuerraSamples V) (σ : Spin V), |guerraEnergy p x σ| ≤ guerraBound p x

def GuerraSpinLogBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ) (B : ℝ),
    (∀ σ, |H σ| ≤ B) →
      |Real.log (partition H)| ≤ Fintype.card V * Real.log 2 + B

def GuerraLogControlStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (x : GuerraSamples V), |guerraLogZ p x| ≤ Fintype.card V * Real.log 2 + guerraBound p x

def GuerraMeasurableLogStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V],
    Measurable (guerraLogZ (V := V) p)

def GuerraSectionBoundStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (h : V → ℝ),
    Integrable (Local.envelope (I := Edge V) 1) (iid (Edge V)).toMeasure →
    Integrable (fun b => Fintype.card V * Real.log 2 + guerraBound p (h, b))
      (iid (Edge V)).toMeasure

def GuerraSectionsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (h : V → ℝ), Integrable (fun b => guerraLogZ p (h, b)) (iid (Edge V)).toMeasure

def GuerraLogTransferStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V],
    Integrable (guerraLogZ p) (guerraJoint p V) ∧
    pressure p (skK V) = (∫ x, guerraLogZ p x ∂guerraJoint p V) / Fintype.card V

def GuerraDisintegrationStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V],
    (∀ h : V → ℝ, Integrable (fun b => guerraLogZ p (h, b)) (iid (Edge V)).toMeasure) ∧
    Integrable (fixedPressure p) (guerraFields p V) ∧
    pressure p (skK V) = ∫ h, fixedPressure p h ∂guerraFields p V

end Parisi
