module
public import Parisi.Gauge.Statements.Sampling
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Parisi
open Local Contracts

section
variable {V : Type} [Fintype V] [DecidableEq V]

def gaugeSlice (a : Noise V) (t : Option (Spin V)) : Measure (Noise V) :=
  match t with
  | none => marginalGauge a
  | some τ => jointGauge a τ

def gaugeRaw (a : Noise V) (t : Option (Spin V)) : Measure (Noise V) :=
  (iid (Features V)).toMeasure.withDensity fun z => ENNReal.ofReal (gaugeLikelihood a t z)

def gaugeMass (a : Noise V) (t : Option (Spin V)) : ℝ :=
  ∫ z, gaugeLikelihood a t z ∂(iid (Features V)).toMeasure

def gaugeNormalized (a : Noise V) (t : Option (Spin V)) (P : Law (Noise V)) : Prop :=
  gaugeRaw a t = ENNReal.ofReal (gaugeMass a t) • P.toMeasure

def gaugeTestLaw (a : Noise V) (t : Option (Spin V)) : Prop :=
  ∀ f : Noise V → ℝ, Integrable f (iid (Features V)).toMeasure →
    Integrable (gaugeDraw a t f) (iid (Features V)).toMeasure ∧
    Integrable f (gaugeSlice a t) ∧
    (∫ z, gaugeDraw a t f z ∂(iid (Features V)).toMeasure) = ∫ z, f z ∂gaugeSlice a t

end

def GaugeCountStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeRegular a →
    ∀ t, gaugeSlice a t = ENNReal.ofReal (2 ^ Fintype.card V) • gaugeRaw a t

def GaugeNormalizeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeRegular a →
    ∀ t, Integrable (gaugeLikelihood a t) (iid (Features V)).toMeasure →
      0 < gaugeMass a t ∧ ∃ P : Law (Noise V), gaugeNormalized a t P

def GaugeIntegrateStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeRegular a →
    ∀ t (f : Noise V → ℝ),
      Integrable (fun z => gaugeLikelihood a t z * f z) (iid (Features V)).toMeasure →
      Integrable f (gaugeRaw a t) ∧
      (∫ z, f z ∂gaugeRaw a t) =
        ∫ z, gaugeLikelihood a t z * f z ∂(iid (Features V)).toMeasure

def GaugeMeasuresStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeRegular a →
    2 ^ Fintype.card V * gaugeMass a none = 1 ∧
    ∀ t, gaugeTestLaw a t ∧ 0 < gaugeMass a t ∧
      ∃ P : Law (Noise V), gaugeNormalized a t P ∧
        gaugeSlice a t = ENNReal.ofReal (2 ^ Fintype.card V * gaugeMass a t) • P.toMeasure

def GaugeCoordinateStatement : Prop :=
  GaussianStatement → ∀ (I : Type) [Fintype I] (j : I),
    Integrable (fun z => z j) (iid I).toMeasure

def GaugeOddStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V),
    gaugeCharacters V → gaugeTransport a →
    ∀ (τ : Spin V) (e : Edge V), edgeSign τ e = -1 →
      Integrable (fun z => gaugeLikelihood a (some τ) z * z (Sum.inr e))
        (iid (Features V)).toMeasure →
      (∫ z, gaugeLikelihood a (some τ) z * z (Sum.inr e) ∂(iid (Features V)).toMeasure) = 0

def GaugeCenteringStatement : Prop :=
  GaussianStatement → ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V),
    gaugeRegular a → ∀ (τ : Spin V) (P : Law (Noise V)),
      0 < gaugeMass a (some τ) → gaugeNormalized a (some τ) P →
      ∀ e : Edge V, edgeSign τ e = -1 →
        Integrable (fun z => z (Sum.inr e)) P.toMeasure ∧
        (∫ z, z (Sum.inr e) ∂P.toMeasure) = 0

end Parisi
