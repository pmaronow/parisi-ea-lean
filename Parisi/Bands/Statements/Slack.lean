module

public import Parisi.Bands.Statements.Threshold
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Contracts Main

def BandsPositiveStatement : Prop :=
  ∀ (ν : OrderLaw) (Q : Law (Law Signed)), QSupport ν Q →
    ∀ {r : ℕ} (I : Fin r → Set ℝ),
      (∀ j, IsOpen (I j) ∧ 0 < ν.toMeasure {q | q.val ∈ I j}) →
      ∀ᵐ G ∂Q.toMeasure, G ∈ bandsEvent I 0

def BandsOpenStatement : Prop :=
  WeakLawsStatement →
  ∀ {r : ℕ} (I : Fin r → Set ℝ), (∀ j, IsOpen (I j)) →
    ∀ c, IsOpen (bandsEvent I c) ∧ MeasurableSet (bandsEvent I c)

def BandsThresholdStatement : Prop :=
  ∀ (Q : Law (Law Signed)) {r : ℕ} (I : Fin r → Set ℝ),
    (∀ᵐ G ∂Q.toMeasure, G ∈ bandsEvent I 0) →
    (∀ n, MeasurableSet (bandsEvent I (bandsCut n))) →
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ 1 - δ < Q.toMeasure.real (bandsEvent I c)

def BandsSlackStatement : Prop :=
  WeakLawsStatement →
  ∀ (ν : OrderLaw) (Q : Law (Law Signed)), QSupport ν Q →
    ∀ {r : ℕ} (I : Fin r → Set ℝ),
      (∀ j, IsOpen (I j) ∧ 0 < ν.toMeasure {q | q.val ∈ I j}) →
      ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ IsOpen (bandsEvent I c) ∧
        MeasurableSet (bandsEvent I c) ∧ 1 - δ < Q.toMeasure.real (bandsEvent I c)

end Parisi
