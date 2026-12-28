module
public import Parisi.FiniteRecursion.Statements.Rows

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

variable {r n : ℕ}

def draws {X : Type} [MeasurableSpace X] (n : ℕ) (w : Law X) : Measure (Fin n → X) :=
  Measure.pi fun _ => w.toMeasure

def privateTest (p : Parameters) (q : Grid r) (s : Set (Fin n → ℝ))
    (x : ℝ) (z : Marks r ℝ) (a : Labels r n) : ℝ≥0∞ :=
  (iid (Fin n)).toMeasure {e | observation p q x z a e ∈ s}

def SampleMapsStatement : Prop :=
  ReplicasStatement →
  (∀ (X : Type) [MeasurableSpace X] (n : ℕ), Measurable (draws (X := X) n)) ∧
  ∀ (r : ℕ) (q : Grid r), Measurable (leafArray q) ∧
    Measurable (fun w : Law (Branches r) => (replicas w).toMeasure.map (leafArray q))

def SampleKernelStatement : Prop :=
  ReplicasStatement → SampleMapsStatement → ∀ (p : Parameters) (r n : ℕ) (m : Fin r → ℝ)
    (q : Grid r), AEMeasurable (blockKernel p n) (sampled m q)

def ArrayExpandStatement : Prop :=
  ReplicasStatement → SampleMapsStatement → SampleKernelStatement →
  ∀ (p : Parameters) (r n : ℕ) (m : Fin r → ℝ) (q : Grid r)
    (s : Set (Fin n → ℝ)), MeasurableSet s →
    ((sampled m q).bind (blockKernel p n)) s =
      ∫⁻ w, ∫⁻ α, blockKernel p n (leafArray q α) s ∂(replicas w).toMeasure
        ∂(weightLaw m).toMeasure

def LeadingStatement : Prop :=
  ReplicasStatement → FrozenStatement →
  ∀ (p : Parameters) (r n : ℕ) (q : Grid r), StrictMono q →
  ∀ (s : Set (Fin n → ℝ)) (w : Law (Branches r)),
    (∫⁻ α, blockKernel p n (leafArray q α) s ∂(replicas w).toMeasure) =
      ∫⁻ a, frozen p q a s ∂draws n w

def PrivateTestStatement : Prop :=
  ObservationMeasurableStatement →
  ∀ (p : Parameters) (r n : ℕ) (q : Grid r) (s : Set (Fin n → ℝ)), MeasurableSet s →
    Measurable (fun u : ℝ × Marks r ℝ × Labels r n => privateTest p q s u.1 u.2.1 u.2.2) ∧
    ∀ a : Labels r n, frozen p q a s =
      ∫⁻ x, ∫⁻ z, privateTest p q s x z a ∂(markLaw (normals r)).toMeasure ∂normal.toMeasure

def PairsStatement : Prop :=
  ObservationMeasurableStatement →
  ∀ (p : Parameters) (r n : ℕ) (q : Grid r) (D : Env r),
    ((draws n D.2.1).prod (iid (Fin n)).toMeasure).map
      (fun u => observation p q D.1 D.2.2 u.1 u.2) = draws n (oneDraw p q D)

def PairTestStatement : Prop :=
  ObservationMeasurableStatement → PairsStatement →
  ∀ (p : Parameters) (r n : ℕ) (q : Grid r) (s : Set (Fin n → ℝ)), MeasurableSet s →
    ∀ D : Env r, draws n (oneDraw p q D) s =
      ∫⁻ a, privateTest p q s D.1 D.2.2 a ∂draws n D.2.1

def MixtureExpandStatement : Prop :=
  ReplicasStatement → SampleMapsStatement →
  ∀ (p : Parameters) (r n : ℕ) (m : Fin r → ℝ) (q : Grid r), Measurable (oneDraw p q) →
  ∀ (s : Set (Fin n → ℝ)), MeasurableSet s →
    ((mixture p m q).toMeasure.bind (draws n)) s =
      ∫⁻ D, draws n (oneDraw p q D) s ∂(environment m).toMeasure

def ChangeOrderStatement : Prop :=
  ReplicasStatement → SampleMapsStatement →
  ∀ (r n : ℕ) (m : Fin r → ℝ) (F : ℝ → Marks r ℝ → Labels r n → ℝ≥0∞),
    Measurable (fun u : ℝ × Marks r ℝ × Labels r n => F u.1 u.2.1 u.2.2) →
    (∫⁻ w, ∫⁻ a, ∫⁻ x, ∫⁻ z, F x z a ∂(markLaw (normals r)).toMeasure ∂normal.toMeasure
      ∂draws n w ∂(weightLaw m).toMeasure) =
    ∫⁻ D, ∫⁻ a, F D.1 D.2.2 a ∂draws n D.2.1 ∂(environment m).toMeasure

def SampleBlocksStatement : Prop :=
  ∀ (p : Parameters) (r n : ℕ) (m : Fin r → ℝ) (q : Grid r), StrictMono q →
    ((sampled m q).bind (blockKernel p n)) =
      (mixture p m q).toMeasure.bind (draws n)

end Parisi.FiniteRecursion
