module
public import Parisi.Cascade.Data
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.ArraySynchronization

@[expose] public section
noncomputable section
open MeasureTheory Set OAI.IsingPerceptron
namespace Parisi.GramDuplication
open Parisi.Cascade

def realArray (R : Arr) : RealArray := fun i j => (R i j).val

def link {n : ℕ} (P : Law Arr) (A : Set (Block 1 n)) (t : Set Signed) (i j : ℕ) : ℝ :=
  P.toMeasure.real ((block n ⁻¹' A) ∩ {R | R i j ∈ t})

def PreservingStatement : Prop :=
  ∀ P : Law Arr, GramLaw P → ∀ e : Equiv.Perm ℕ,
    MeasurePreserving (fun (R : Arr) i j => R (e i) (e j)) P.toMeasure P.toMeasure

def ZeroEventStatement : Prop :=
  ∀ P : Law Arr, BorelGG P → ∀ n : ℕ, 2 ≤ n →
    ∀ A : Set (Block 1 n), MeasurableSet A → ∀ t : Set Signed, MeasurableSet t →
      (n : ℝ) * link P A t 0 n =
        P.toMeasure.real (block n ⁻¹' A) * P.toMeasure.real {R | R 0 1 ∈ t} +
          ∑ j ∈ Finset.Ico 1 n, link P A t 0 j

def RotateEventStatement : Prop :=
  ∀ (P : Law Arr) (n : ℕ), 2 ≤ n → ∀ i : Fin n,
    MeasurePreserving (fun (R : Arr) j k =>
      R (Equiv.swap 0 i.val j) (Equiv.swap 0 i.val k)) P.toMeasure P.toMeasure →
    ∀ A : Set (Block 1 n), MeasurableSet A →
      ∃ C : Set (Block 1 n), MeasurableSet C ∧
        P.toMeasure.real (block n ⁻¹' C) = P.toMeasure.real (block n ⁻¹' A) ∧
        ∀ t : Set Signed, MeasurableSet t → ∀ j : ℕ,
          link P C t 0 j = link P A t i.val (Equiv.swap 0 i.val j)

def SwapSumStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (i : Fin n) (g : ℕ → ℝ),
    (∑ j ∈ Finset.Ico 1 n, g (Equiv.swap 0 i.val j)) =
      ∑ j ∈ Finset.univ.erase i, g j.val

def EntryStatement : Prop :=
  ∀ P : Law Arr, GramLaw P → BorelGG P →
    HasEntryGhirlandaGuerra (fun R : Arr => R) P.toMeasure

def PivotStatement : Prop :=
  ∀ P : Law Arr, GramLaw P → BorelGG P → HasGhirlandaGuerra realArray P.toMeasure

end Parisi.GramDuplication
