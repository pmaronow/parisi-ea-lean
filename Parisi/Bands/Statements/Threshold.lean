module

public import Parisi.Model.Public

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Parisi

def bandsEvent {r : ℕ} (I : Fin r → Set ℝ) (c : ℝ) : Set (Law Signed) :=
  {G | ∀ j, c < G.toMeasure.real {x | x.val ∈ I j}}

def bandsCut (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def BandsSignedOpenStatement : Prop :=
  Measurable embed ∧
    ∀ (ν : OrderLaw) (I : Set ℝ), IsOpen I →
      IsOpen {x : Signed | x.val ∈ I} ∧
      (onSigned ν).toMeasure {x | x.val ∈ I} = ν.toMeasure {q | q.val ∈ I}

def BandsSupportMassStatement : Prop :=
  ∀ (G H : Law Signed), G.toMeasure.support = H.toMeasure.support →
    ∀ U : Set Signed, IsOpen U → 0 < H.toMeasure U → 0 < G.toMeasure.real U

def BandsExhaustionStatement : Prop :=
  (∀ n, 0 < bandsCut n) ∧
    ∀ {r : ℕ} (I : Fin r → Set ℝ),
      Monotone (fun n => bandsEvent I (bandsCut n)) ∧
      (⋃ n, bandsEvent I (bandsCut n)) = bandsEvent I 0

def BandsFullLimitStatement : Prop :=
  ∀ (Q : Law (Law Signed)) (E : ℕ → Set (Law Signed)), Monotone E →
    (∀ n, MeasurableSet (E n)) → (∀ᵐ G ∂Q.toMeasure, G ∈ ⋃ n, E n) →
    Tendsto (fun n => Q.toMeasure.real (E n)) atTop (𝓝 1)

end Parisi
