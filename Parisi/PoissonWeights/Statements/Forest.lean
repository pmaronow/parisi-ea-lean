module
public import Parisi.PoissonWeights.Statements.Index

@[expose] public section
noncomputable section
open MeasureTheory OAI.IsingPerceptron
namespace Parisi.PoissonWeights
open Cascade

abbrev Vertex (r : ℕ) := Σ i : Fin r, Branches i.val
abbrev ChildIndex (r : ℕ) := ℕ × ℕ × Vertex r

def place (r : ℕ) : Option (ChildIndex r) → Vertex (r+1)
  | none => ⟨0, Fin.elim0⟩
  | some (n,k,v) => ⟨v.1.succ, Fin.cons (Nat.pair n k) v.2⟩

def flat (r : ℕ) (ω : Forest r) (v : Vertex r) : Cloud := ω v.1 v.2
def nest (r : ℕ) (g : Vertex r → Cloud) : Forest r := fun i β => g ⟨i,β⟩

def rows {X : Type} [MeasurableSpace X] (μ : Measure X) : Measure (ℕ → ℕ → X) :=
  Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => μ

instance {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (rows μ) := by
  unfold rows
  infer_instance

def flatLaw {r : ℕ} (m : Fin r → ℝ) : Measure (Vertex r → Cloud) :=
  Measure.infinitePi fun v : Vertex r => (arrivals (m v.1)).toMeasure

instance {r : ℕ} (m : Fin r → ℝ) : IsProbabilityMeasure (flatLaw m) := by
  unfold flatLaw
  infer_instance

def PlaceBijectiveStatement : Prop :=
  ∀ r, Function.Bijective (place r)

def ReindexPiStatement : Prop :=
  ∀ (I J X : Type) [MeasurableSpace X] (μ : I → Law X) (f : J → I),
    Function.Bijective f →
    MeasurePreserving (fun g : I → X => fun j => g (f j))
      (Measure.infinitePi fun i => (μ i).toMeasure)
      (Measure.infinitePi fun j => (μ (f j)).toMeasure)

def FlattenStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ),
    MeasurePreserving (flat r) (forestLaw m).toMeasure (flatLaw m) ∧
    MeasurePreserving (nest r) (flatLaw m) (forestLaw m).toMeasure

def SeparateRootStatement : Prop :=
  ∀ (r : ℕ) (m : Fin (r+1) → ℝ),
    MeasurePreserving (fun g : Option (ChildIndex r) → Cloud =>
      (g none, fun p => g (some p)))
      (Measure.infinitePi fun j => (arrivals (m (place r j).1)).toMeasure)
      ((arrivals (m 0)).toMeasure.prod
        (Measure.infinitePi fun p : ChildIndex r =>
          (arrivals (Fin.tail m p.2.2.1)).toMeasure))

def GroupChildrenStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ),
    MeasurePreserving (fun g : ChildIndex r → Cloud => fun n k v => g (n,k,v))
      (Measure.infinitePi fun p : ChildIndex r => (arrivals (m p.2.2.1)).toMeasure)
      (rows (flatLaw m))

def MapRowsStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → Y), MeasurePreserving f μ ν →
    MeasurePreserving (fun g : ℕ → ℕ → X => fun n k => f (g n k)) (rows μ) (rows ν)

def SplitForestStatement : Prop :=
  ∀ (r : ℕ) (m : Fin (r+1) → ℝ),
    MeasurePreserving (fun ω : Forest (r+1) => (rootCloud ω, below ω))
      (forestLaw m).toMeasure
      ((arrivals (m 0)).toMeasure.prod (rows (forestLaw (Fin.tail m)).toMeasure))

def ArrivalAdapterStatement : Prop :=
  ∀ a : ℝ, (arrivals a).toMeasure = labeledPoissonLaw (intensityComponents (powerIntensity a))

def PackStepStatement : Prop :=
  ∀ (r : ℕ) (m : Fin (r+1) → ℝ) (b : ℕ → ℝ), b 0 = m 0 →
    MeasurePreserving (pack r) (forestLaw (Fin.tail m)).toMeasure
      (labeledCascadeLaw r (fun j => b (j+1))).toMeasure →
    MeasurePreserving (pack (r+1)) (forestLaw m).toMeasure
      (labeledCascadeLaw (r+1) b).toMeasure

def PackLawStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (b : ℕ → ℝ), (∀ i : Fin r, b i.val = m i) →
    MeasurePreserving (pack r) (forestLaw m).toMeasure (labeledCascadeLaw r b).toMeasure

def joinForest (r : ℕ) (e : Cloud) (f : ℕ → ℕ → Forest r) : Forest (r+1) :=
  Fin.cases (motive := fun i => Branches i.val → Cloud) (fun _ => e)
    (fun i (β : Branches (i.val+1)) => f (Nat.unpair (β 0)).1 (Nat.unpair (β 0)).2 i (Fin.tail β))

def unpack : (r : ℕ) → LabeledTree r → Forest r
  | 0, _ => fun i => Fin.elim0 i
  | r+1, t => joinForest r t.1 (fun n k => unpack r (t.2 n k))

def JoinSplitStatement : Prop :=
  ∀ (r : ℕ) (ω : Forest (r+1)), joinForest r (rootCloud ω) (below ω) = ω

def SplitJoinStatement : Prop :=
  ∀ (r : ℕ) (e : Cloud) (f : ℕ → ℕ → Forest r),
    rootCloud (joinForest r e f) = e ∧ below (joinForest r e f) = f

def UnpackMeasurableStatement : Prop :=
  ∀ r, Measurable (unpack r)

def PackInverseStatement : Prop :=
  ∀ r, Function.LeftInverse (unpack r) (pack r) ∧ Function.RightInverse (unpack r) (pack r)

def PackEquivStatement : Prop :=
  ∀ r, ∃ e : Forest r ≃ᵐ LabeledTree r, (⇑e = pack r) ∧ (⇑e.symm = unpack r)

end Parisi.PoissonWeights
