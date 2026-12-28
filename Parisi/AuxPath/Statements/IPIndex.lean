module
public import Parisi.AuxPath.Statements.IPKernel
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.RetainedDisplacement

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory OAI.IsingPerceptron
open scoped ENNReal
namespace Parisi
open Spatial

namespace AuxPath.IP

def ipExponent (d : Dim) (i : ℕ) := ((i : ℝ) + 1) / levels d

abbrev Prefix (n : ℕ) := Σ i : Fin n, Cascade.Branches i.val

def nodeIndex (n : ℕ) : Option (ℕ × ℕ × Prefix n) → Prefix (n+1)
  | none => ⟨0, Fin.elim0⟩
  | some (a,b,⟨i,α⟩) => ⟨i.succ, Fin.cons (Nat.pair a b) α⟩

def splitForest (n : ℕ) (w : Cascade.Forest (n+1)) :
    Cascade.Cloud × (ℕ → ℕ → Cascade.Forest n) :=
  (w 0 Fin.elim0, fun a b i α => w i.succ (Fin.cons (Nat.pair a b) α))

def labelForest : (n : ℕ) → Cascade.Forest n → LabeledTree n
  | 0, _ => PUnit.unit
  | n+1, w => ((splitForest n w).1, fun a b => labelForest n ((splitForest n w).2 a b))

def decode : (n : ℕ) → LabeledLeaf n → Cascade.Branches n
  | 0, _ => Fin.elim0
  | n+1, v => Fin.cons (Nat.pair v.1.1 v.1.2) (decode n v.2)

def vertex : (n : ℕ) → (i : Fin n) → Cascade.Branches (i.val + 1) → ForestVertex n
  | 0, i => i.elim0
  | n+1, i => Fin.cases
    (motive := fun j : Fin (n+1) => Cascade.Branches (j.val + 1) → ForestVertex (n+1))
    (fun α => ((Nat.unpair (α 0)).1, (Nat.unpair (α 0)).2, none))
    (fun j α => ((Nat.unpair (α 0)).1, (Nat.unpair (α 0)).2, some (vertex n j (Fin.tail α)))) i

def decodedWeights (n : ℕ) (w : LabeledTree n) : Law (Cascade.Branches n) :=
  (labeledLeafLaw n w).toProbabilityMeasure.map (decode n)

abbrev Coord (d : Dim) (L : Side) :=
  LabeledTree (depth d) × (ForestVertex (depth d) → Vec d L)

def coordLaw (d : Dim) (L : Side) : Measure (Coord d L) :=
  (labeledCascadeLaw (depth d) (ipExponent d)).toMeasure.prod
    (Measure.infinitePi (fun _ : ForestVertex (depth d) => (iid (Torus d L)).toMeasure))

variable {d : Dim} {L : Side}

def coordK (p : Coord d L) : Measure (LabeledLeaf (depth d)) :=
  labeledLeafLaw (depth d) p.1

def coordZ (p : Coord d L) (v : LabeledLeaf (depth d)) : Spatial.Path d L :=
  fun i => p.2 (edgeAt (depth d) v i)

def readTree (p : Coord d L) : Tree d L :=
  (decodedWeights (depth d) p.1, fun i α => p.2 (vertex (depth d) i α))

abbrev NoiseEnv (d : Dim) (L : Side) := NoiseTree (Vec d L) (depth d)
abbrev NoisePath (d : Dim) (L : Side) := NoiseLeaf (Vec d L) (depth d)

def noiseLaw (d : Dim) (L : Side) : Measure (NoiseEnv d L) :=
  (noiseCascadeLaw (Vec d L) (depth d) (ipExponent d) (fun _ => iid (Torus d L))).toMeasure

def noiseK (p : NoiseEnv d L) : Measure (NoisePath d L) :=
  noiseLeafKernel (Vec d L) (depth d) p

def noiseZ (_ : NoiseEnv d L) (v : NoisePath d L) : Spatial.Path d L :=
  noiseLeafMark (depth d) v

def toNoise (p : Coord d L) : NoiseEnv d L :=
  labeledNoiseJoin (Vec d L) (depth d) (p.1, markForestOfCoords (Vec d L) (depth d) p.2)

def toNoisePath (p : Coord d L) (v : LabeledLeaf (depth d)) : NoisePath d L :=
  labeledNoiseLeaf (Vec d L) (depth d) (p.1, markForestOfCoords (Vec d L) (depth d) p.2) v

end AuxPath.IP
open AuxPath.IP

def auxPathIPLevelsStatement : Prop :=
  ∀ d : Dim, CascadeExponents (depth d) (ipExponent d)

def auxPathIPNodesStatement : Prop :=
  ∀ n : ℕ, Function.Bijective (nodeIndex n)

def auxPathIPSplitStatement : Prop :=
  auxPathIPNodesStatement →
  ∀ (n : ℕ) (m : Fin (n+1) → ℝ),
    MeasurePreserving (splitForest n) (Cascade.forestLaw m).toMeasure
      ((Cascade.arrivals (m 0)).toMeasure.prod
        (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ =>
          (Cascade.forestLaw (Fin.tail m)).toMeasure))

def auxPathIPForestStatement : Prop :=
  auxPathIPSplitStatement → auxPathIPNodesStatement →
  ∀ (n : ℕ) (b : ℕ → ℝ),
    MeasurePreserving (labelForest n)
      (Cascade.forestLaw (fun i : Fin n => b i.val)).toMeasure
      (labeledCascadeLaw n b).toMeasure

def auxPathIPLabelsStatement : Prop :=
  ∀ n : ℕ, Function.Bijective (decode n) ∧
    ∀ (m : Fin n → ℝ) (w : Cascade.Forest n) (v : LabeledLeaf n),
      labeledLeafWeight n (labelForest n w) v = Cascade.leafMass m w (decode n v)

def auxPathIPNormalizeStatement : Prop :=
  auxPathIPLabelsStatement →
  ∀ (n : ℕ) (m : Fin n → ℝ) (w : Cascade.Forest n),
    let T := rawTreeTotal n (labeledTreeForget n (labelForest n w))
    0 < T → T < ∞ → decodedWeights n (labelForest n w) = Cascade.weights m w

def auxPathIPWeightMeasStatement : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ),
    Measurable (Cascade.weights m) ∧ Measurable (decodedWeights n)

def auxPathIPWeightLawStatement : Prop :=
  auxPathIPForestStatement → auxPathIPSplitStatement → auxPathIPNodesStatement →
  auxPathIPNormalizeStatement →
  auxPathIPLabelsStatement → auxPathIPWeightMeasStatement →
  ∀ (n : ℕ) (b : ℕ → ℝ), CascadeExponents n b →
    MeasurePreserving (decodedWeights n) (labeledCascadeLaw n b).toMeasure
      (Cascade.weightLaw (fun i : Fin n => b i.val)).toMeasure

def auxPathIPVertexStatement : Prop :=
  ∀ n : ℕ, Function.Bijective (fun p : Σ i : Fin n, Cascade.Branches (i.val+1) =>
    vertex n p.1 p.2)

def auxPathIPEdgeStatement : Prop :=
  ∀ (n : ℕ) (v : LabeledLeaf n) (i : Fin n),
      vertex n i (Cascade.child (decode n v) i) = edgeAt n v i

def auxPathIPMarksStatement : Prop :=
  auxPathIPVertexStatement →
  ∀ (n : ℕ) (A : Type) [MeasurableSpace A] (μ : Law A),
    MeasurePreserving (fun g : ForestVertex n → A =>
      (fun i α => g (vertex n i α) : Cascade.Marks n A))
      (Measure.infinitePi fun _ : ForestVertex n => μ.toMeasure)
      (Cascade.markLaw (fun _ : Fin n => μ)).toMeasure

def auxPathIPCoordStatement : Prop :=
  auxPathIPEdgeStatement →
  ∀ (d : Dim) (L : Side),
    MeasurePreserving (readTree (d := d) (L := L)) (coordLaw d L) (treeLaw d L) →
    matched (coordLaw d L) coordK coordZ

def auxPathIPNoiseJoinStatement : Prop :=
  ∀ (d : Dim) (L : Side), CascadeExponents (depth d) (ipExponent d) →
    MeasurePreserving (toNoise (d := d) (L := L)) (coordLaw d L) (noiseLaw d L) ∧
    ∀ᵐ p ∂coordLaw d L,
      (coordK p).map (toNoisePath p) = noiseK (toNoise p)

def auxPathIPNoiseMatchStatement : Prop :=
  ∀ (d : Dim) (L : Side),
    matched (coordLaw d L) coordK coordZ →
    MeasurePreserving (toNoise (d := d) (L := L)) (coordLaw d L) (noiseLaw d L) →
    (∀ᵐ p ∂coordLaw d L, (coordK p).map (toNoisePath p) = noiseK (toNoise p)) →
    matched (noiseLaw d L) noiseK noiseZ

def auxPathIPIndexStatement : Prop :=
  ∀ (d : Dim) (L : Side), CascadeExponents (depth d) (ipExponent d) ∧
    matched (coordLaw d L) coordK coordZ ∧ matched (noiseLaw d L) noiseK noiseZ

end Parisi
