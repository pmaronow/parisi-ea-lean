module
public import Parisi.AuxKernel.Statements.Fields
public import Parisi.Cascade.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

abbrev AKTail (r : ℕ) := ∀ i : Fin r, Branches (i.val+1) → Cloud
abbrev AKChildIndex (r : ℕ) := (i : Fin r) × Branches (i.val + 1)
abbrev AKParent (r : ℕ) := (i : Fin r) × Branches i.val

variable {r : ℕ}

def akTailLaw (m : Fin r → ℝ) : Law (AKTail r) :=
  (Measure.infinitePi fun i : Fin r =>
    Measure.infinitePi fun _ : Branches (i.val+1) => (arrivals (m i)).toMeasure).toProbabilityMeasure

def akSplit (ω : Forest (r+1)) : Cloud × AKTail r :=
  (ω 0 (fun _ => 0), fun i => ω i.succ)

def akSlot (p : ℕ × (ℕ × AKParent r)) : AKChildIndex r :=
  ⟨p.2.2.1, Fin.cons (Nat.pair p.1 p.2.1) p.2.2.2⟩

def akChildren (z : AKTail r) (j k : ℕ) : Forest r :=
  fun i β => z i (Fin.cons (Nat.pair j k) β)

def akChildrenLaw (m : Fin r → ℝ) : Measure (ℕ → ℕ → Forest r) :=
  Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => (forestLaw m).toMeasure

def AKRootStatement : Prop :=
  ∀ (r : ℕ) (m : Fin (r+1) → ℝ), MeasurePreserving akSplit (forestLaw m).toMeasure
    ((arrivals (m 0)).toMeasure.prod (akTailLaw (Fin.tail m)).toMeasure)

def AKSlotStatement : Prop :=
  ∀ r : ℕ, Function.Injective (akSlot (r := r))

def AKReindexStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), Function.Injective (akSlot (r := r)) →
    MeasurePreserving (fun z : AKTail r => fun p : ℕ × (ℕ × AKParent r) =>
        z (akSlot p).1 (akSlot p).2)
      (akTailLaw m).toMeasure
      (Measure.infinitePi fun p : ℕ × (ℕ × AKParent r) => (arrivals (m p.2.2.1)).toMeasure)

def AKCurryStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), MeasurePreserving
    (fun z : ℕ × (ℕ × AKParent r) → Cloud => fun j k => fun i : Fin r =>
      fun β : Branches i.val => z (j,k,⟨i,β⟩))
    (Measure.infinitePi fun p : ℕ × (ℕ × AKParent r) => (arrivals (m p.2.2.1)).toMeasure)
    (akChildrenLaw m)

def AKForestSplitStatement : Prop :=
  ∀ (r : ℕ) (m : Fin (r+1) → ℝ), MeasurePreserving
    (fun ω : Forest (r+1) => ((akSplit ω).1, akChildren (akSplit ω).2))
    (forestLaw m).toMeasure ((arrivals (m 0)).toMeasure.prod (akChildrenLaw (Fin.tail m)))

def AKMassStepStatement : Prop :=
  ∀ (r : ℕ) (m : Fin (r+1) → ℝ) (ω : Forest (r+1)) (α : Branches (r+1)),
    leafMass m ω α =
      jump (akSplit ω).1 (α 0) * leafMass (Fin.tail m)
        (akChildren (akSplit ω).2 (Nat.unpair (α 0)).1 (Nat.unpair (α 0)).2) (Fin.tail α)

def akRaw (d : Dim) (L : Side) : Measure (Forest (depth d) × AKMarks d L) :=
  (forestLaw (exponent d)).toMeasure.prod (akMarksLaw d L).toMeasure

def akRealize {d : Dim} {L : Side} (p : Forest (depth d) × AKMarks d L) : Tree d L :=
  (weights (exponent d) p.1, p.2)

def AKRealizeLawStatement : Prop :=
  ∀ (d : Dim) (L : Side), MeasurePreserving akRealize (akRaw d L) (treeLaw d L)

def AKRawGoodStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L), ∀ᵐ p ∂akRaw d L, ∀ σ,
    Integrable (fun α => Real.exp (twist a (leafField (akRealize p) α) σ))
      (akRealize p).1.toMeasure

end Parisi
