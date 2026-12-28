module
public import Parisi.CascadeMarking.Statements.Prefix
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.RetainedDisplacement

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade OAI.IsingPerceptron
open scoped ENNReal
namespace Parisi.CascadeMarking

variable {T : Type}

abbrev Slot (r : ℕ) := Σ i : Fin r, Branches (i.val+1)

def slot : (r : ℕ) → ForestVertex r → Slot r
  | 0, v => v.elim
  | _+1, (d,k,none) => ⟨0, fun _ => Nat.pair d k⟩
  | n+1, (d,k,some v) =>
    let w := slot n v
    ⟨w.1.succ, Fin.cons (Nat.pair d k) w.2⟩

def labels : (r : ℕ) → LabeledLeaf r → Branches r
  | 0, _ => Fin.elim0
  | n+1, v => Fin.cons (Nat.pair v.1.1 v.1.2) (labels n v.2)

def coords (r : ℕ) (z : Marks r T) (v : ForestVertex r) : T :=
  z (slot r v).1 (slot r v).2

structure Packing (r : ℕ) (b : ℕ → ℝ) where
  tree : Forest r → LabeledTree r
  leaf : Branches r ≃ LabeledLeaf r
  law : MeasurePreserving tree (forestLaw (cut r b)).toMeasure (labeledCascadeLaw r b).toMeasure
  decode : ∀ α, labels r (leaf α) = α
  branch : ∀ ω α, labeledLeafWeight r (tree ω) (leaf α) = leafMass (cut r b) ω α

def SlotStatement : Prop :=
  ∀ r : ℕ, Function.Injective (slot r) ∧
    ∀ v, (slot r v).1.val = forestVertexDepth r v

def EdgeStatement : Prop :=
  ∀ (r : ℕ) (v : LabeledLeaf r) (i : Fin r),
    slot r (edgeAt r v i) = ⟨i, child (labels r v) i⟩

variable [MeasurableSpace T]

def coordLaw (r : ℕ) (μ : ℕ → Law T) : Measure (ForestVertex r → T) :=
  Measure.infinitePi fun v : ForestVertex r => (μ (forestVertexDepth r v)).toMeasure

def source (r : ℕ) (b : ℕ → ℝ) (μ : ℕ → Law T) : Measure (Forest r × Marks r T) :=
  (forestLaw (cut r b)).toMeasure.prod (markLaw (cut r μ)).toMeasure

def markedTree {r : ℕ} {b : ℕ → ℝ} (P : Packing r b) (p : Forest r × Marks r T) :
    LabeledTree r × MarkForest T r :=
  (P.tree p.1, markForestOfCoords T r (coords r p.2))

def joined {r : ℕ} {b : ℕ → ℝ} (P : Packing r b) (p : Forest r × Marks r T) :
    NoiseTree T r := labeledNoiseJoin T r (markedTree P p)

def readLeaf {r : ℕ} {b : ℕ → ℝ} (P : Packing r b) (p : Forest r × Marks r T)
    (α : Branches r) : NoiseLeaf T r :=
  labeledNoiseLeaf T r (markedTree P p) (P.leaf α)

def CoordinateStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] (μ : ℕ → Law T),
    Function.Injective (slot r) → (∀ v, (slot r v).1.val = forestVertexDepth r v) →
    MeasurePreserving (coords r) (markLaw (cut r μ)).toMeasure (coordLaw r μ)

def JoinAdapterStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] [Nonempty T] (b : ℕ → ℝ) (μ : ℕ → Law T)
    (P : Packing r b),
    MeasurePreserving (coords r) (markLaw (cut r μ)).toMeasure (coordLaw r μ) →
    MeasurePreserving (joined P) (source r b μ) (noiseCascadeLaw T r b μ).toMeasure

def JoinStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] [Nonempty T] (b : ℕ → ℝ) (μ : ℕ → Law T)
    (P : Packing r b),
    MeasurePreserving (joined P) (source r b μ) (noiseCascadeLaw T r b μ).toMeasure

def ReadLeafStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] (b : ℕ → ℝ) (P : Packing r b)
    (p : Forest r × Marks r T) (α : Branches r),
    noiseLeafMark r (readLeaf P p α) = pathMarks α p.2

def TerminalSweepStatement : Prop :=
  ∀ (r : ℕ) (T S : Type) (V : ℕ → S → ℝ) (u : ℕ → S × T → S) (s : S)
    (v : NoiseLeaf T r), noiseLeafTerminal r V u s v = V r (sweep r u s (noiseLeafMark r v))

def TerminalStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] (b : ℕ → ℝ) (μ : ℕ → Law T)
    (X : (Fin r → T) → ℝ), Ready r b μ X → ∀ (P : Packing r b)
    (p : Forest r × Marks r T) (α : Branches r) (s : Fin r → T),
    noiseLeafTerminal r (value r b μ X) (writeMark r) s (readLeaf P p α) = X (pathMarks α p.2)

end Parisi.CascadeMarking
