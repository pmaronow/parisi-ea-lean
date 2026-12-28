module
public import Parisi.Core.Base

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi

abbrev GuerraSamples (V : Type) := (V → ℝ) × (Edge V → ℝ)

abbrev guerraFields (p : Parameters) (V : Type) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi fun _ : V => gaussianReal 0 p.γ.toNNReal

abbrev guerraJoint (p : Parameters) (V : Type) [Fintype V] : Measure (GuerraSamples V) :=
  (guerraFields p V).prod (iid (Edge V)).toMeasure

def guerraSplit {V : Type} (z : Noise V) : GuerraSamples V :=
  (fun i => z (.inl i), fun e => z (.inr e))

def guerraScale (p : Parameters) {V : Type} (x : V → ℝ) (i : V) : ℝ :=
  Real.sqrt p.γ * x i

def guerraDecode (p : Parameters) {V : Type} (z : Noise V) : GuerraSamples V :=
  (guerraScale p (guerraSplit z).1, (guerraSplit z).2)

def guerraEnergy {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (x : GuerraSamples V) (σ : Spin V) : ℝ :=
  (∑ e : Edge V, Real.sqrt (p.t / Fintype.card V) * x.2 e * edgeSign σ e) +
    ∑ i, x.1 i * sign (σ i)

def GuerraSplitNoiseStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    MeasurePreserving (guerraSplit (V := V)) (iid (Features V)).toMeasure
      ((iid V).toMeasure.prod (iid (Edge V)).toMeasure)

def GuerraScaleFieldsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V],
    MeasurePreserving (guerraScale p) (iid V).toMeasure (guerraFields p V)

def GuerraJointLawStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V],
    MeasurePreserving (guerraDecode p) (iid (Features V)).toMeasure (guerraJoint p V)

def GuerraEdgeEntryStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (e : Edge V),
    edgeEntry (skK V) e = (Fintype.card V : ℝ)⁻¹

def GuerraEnergyStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (z : Noise V),
    profileEnergy p (skK V) z = guerraEnergy p (guerraDecode p z)

end Parisi
