module
public import Parisi.Cascade.Defs
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.ChildLabel

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade OAI.IsingPerceptron
open scoped ENNReal
namespace Parisi.CascadeSamples

abbrev Address (r : ℕ) := Σ i : Fin r, Branches i.val
abbrev Flat (r : ℕ) := Address r → Cloud
abbrev Split (r : ℕ) := Cloud × (ℕ → ℕ → Flat r)

def truncateB (r : ℕ) (b : ℕ → ℝ) : Fin r → ℝ := fun i => b i.val

def shiftB (b : ℕ → ℝ) : ℕ → ℝ := fun i => b (i+1)

def flatten (r : ℕ) (ω : Forest r) : Flat r := fun p => ω p.1 p.2

def flatLaw (r : ℕ) (b : ℕ → ℝ) : Measure (Flat r) :=
  Measure.infinitePi fun p : Address r => (arrivals (b p.1.val)).toMeasure

instance flatProb (r : ℕ) (b : ℕ → ℝ) : IsProbabilityMeasure (flatLaw r b) := by
  unfold flatLaw
  infer_instance

def location (r : ℕ) : Option (ℕ × ℕ × Address r) → Address (r+1)
  | none => ⟨0, Fin.elim0⟩
  | some (k, l, p) => ⟨p.1.succ, Fin.cons (Nat.pair k l) p.2⟩

def divide (r : ℕ) (g : Flat (r+1)) : Split r :=
  (g (location r none), fun k l p => g (location r (some (k,l,p))))

def splitLaw (r : ℕ) (b : ℕ → ℝ) : Measure (Split r) :=
  (arrivals (b 0)).toMeasure.prod
    (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => flatLaw r (shiftB b))

def layer (r : ℕ) (T : Flat r → LabeledTree r) (x : Split r) : LabeledTree (r+1) :=
  (x.1, fun k l => T (x.2 k l))

def grow : (r : ℕ) → Flat r → LabeledTree r
  | 0, _ => PUnit.unit
  | r+1, g => layer r (grow r) (divide r g)

def tree (r : ℕ) : Forest r → LabeledTree r := grow r ∘ flatten r

def label : (r : ℕ) → Branches r ≃ LabeledLeaf r
  | 0 => Equiv.ofUnique (Branches 0) PUnit
  | r+1 => (Fin.consEquiv (fun _ : Fin (r+1) => ℕ)).symm.trans
      (Equiv.prodCongr Nat.pairEquiv.symm (label r))

def below {r : ℕ} (ω : Forest (r+1)) (j : ℕ) : Forest r :=
  fun i p => ω i.succ (Fin.cons j p)

def FlattenStatement : Prop :=
  ∀ r b, MeasurePreserving (flatten r) (forestLaw (truncateB r b)).toMeasure (flatLaw r b)

def LocationsStatement : Prop :=
  ∀ r, Function.Injective (location r)

def DivideStatement : Prop :=
  ∀ r, Function.Injective (location r) → ∀ b,
    MeasurePreserving (divide r) (flatLaw (r+1) b) (splitLaw r b)

def LayerStatement : Prop :=
  ∀ r b (T : Flat r → LabeledTree r),
    MeasurePreserving T (flatLaw r (shiftB b)) (labeledCascadeLaw r (shiftB b)).toMeasure →
    MeasurePreserving (layer r T) (splitLaw r b) (labeledCascadeLaw (r+1) b).toMeasure

def GrowStatement : Prop :=
  ∀ r b, MeasurePreserving (grow r) (flatLaw r b) (labeledCascadeLaw r b).toMeasure

def TreeLawStatement : Prop :=
  ∀ r b, MeasurePreserving (tree r) (forestLaw (truncateB r b)).toMeasure
    (labeledCascadeLaw r b).toMeasure

def BranchStepStatement : Prop :=
  ∀ (r : ℕ) (m : Fin (r+1) → ℝ) (ω : Forest (r+1)) (α : Branches (r+1)),
    leafMass m ω α =
      jump (ω 0 Fin.elim0) (α 0) * leafMass (Fin.tail m) (below ω (α 0)) (Fin.tail α)

def BranchWeightStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (ω : Forest r) (α : Branches r),
    labeledLeafWeight r (tree r ω) (label r α) = leafMass m ω α

def TotalStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (ω : Forest r),
    labeledLeafMass r (tree r ω) Set.univ = totalMass m ω

end Parisi.CascadeSamples
