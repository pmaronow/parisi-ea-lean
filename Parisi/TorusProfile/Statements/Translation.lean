module
public import Parisi.Core.Base

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi

def tpSpinShift {d : Dim} {L : Side} (a : Torus d L) (σ : Spin (Torus d L)) :
    Spin (Torus d L) := fun x => σ (a + x)

def tpNoiseShift {d : Dim} {L : Side} (a : Torus d L) (ω : Disorder d (Torus d L)) :
    Disorder d (Torus d L) := fun x => ω (a + x)

def tpLawShift {d : Dim} {L : Side} (a : Torus d L) (G : Law (Spin (Torus d L))) :
    Law (Spin (Torus d L)) := G.map (tpSpinShift a)

def tpShiftPermStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Torus d L),
    Function.Bijective (tpSpinShift a) ∧ Measurable (tpSpinShift a)

def tpNoiseLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (a : Torus d L),
    MeasurePreserving (tpNoiseShift a) (disorder p d (Torus d L)).toMeasure
      (disorder p d (Torus d L)).toMeasure

def tpShiftEnergyStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (a : Torus d L)
    (ω : Disorder d (Torus d L)) (σ : Spin (Torus d L)),
    energy p (tpNoiseShift a ω) (tpSpinShift a σ) = energy p ω σ

def tpBoltzmannMassStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Spin V → Spin V),
    Function.Bijective S → ∀ (H H' : Spin V → ℝ), (∀ σ, H' (S σ) = H σ) →
    (∀ σ, (boltzmann H).toMeasure.real {σ} = Real.exp (H σ) / partition H) →
    (∀ σ, (boltzmann H').toMeasure.real {σ} = Real.exp (H' σ) / partition H') →
    ∀ σ, (boltzmann H).toMeasure.real {σ} = (boltzmann H').toMeasure.real {S σ}

def tpAtomicMapStatement : Prop :=
  ∀ (X : Type) [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (S : X → X), Function.Bijective S → Measurable S → ∀ P Q : Law X,
    (∀ x, P.toMeasure.real {x} = Q.toMeasure.real {S x}) → P.map S = Q

def tpBoltzmannMapStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Spin V → Spin V),
    Function.Bijective S → Measurable S →
    ∀ (H H' : Spin V → ℝ), (∀ σ, H' (S σ) = H σ) →
      (boltzmann H).map S = boltzmann H'

def tpGibbsShiftStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (a : Torus d L)
    (ω : Disorder d (Torus d L)),
    tpLawShift a (gibbs p ω) = gibbs p (tpNoiseShift a ω)

def tpLawMeasurableStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (S : X → X), Measurable S →
    Measurable (fun P : Law X => P.map S)

def tpInvariantMapStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (P : Law X) (U : X → X) (f : X → Y) (M : Y → Y),
    MeasurePreserving U P.toMeasure P.toMeasure → Measurable f → Measurable M →
    (∀ x, M (f x) = f (U x)) → (P.map f).map M = P.map f

def tpTranslationStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (a : Torus d L),
    Measurable (tpSpinShift a) ∧ Measurable (tpLawShift a) ∧
    (finite p d L).map (tpLawShift a) = finite p d L

end Parisi
