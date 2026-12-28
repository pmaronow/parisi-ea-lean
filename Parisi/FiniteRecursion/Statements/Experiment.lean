module
public import Parisi.Cascade.Interface
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

abbrev Tree (r : ℕ) := Law (Branches r) × Marks r ℝ
abbrev Env (r : ℕ) := ℝ × Tree r
abbrev Grid (r : ℕ) := Fin (r+1) → UnitQ
abbrev Labels (r n : ℕ) := Fin n → Branches r

variable {r n : ℕ}

def normal : Law ℝ := (gaussianReal 0 1).toProbabilityMeasure
def normals (r : ℕ) : Fin r → Law ℝ := fun _ => normal
def tree (m : Fin r → ℝ) : Measure (Tree r) := markedLaw m (normals r)
instance treeProbability (m : Fin r → ℝ) : IsProbabilityMeasure (tree m) := by
  unfold tree markedLaw
  infer_instance

def environment (m : Fin r → ℝ) : Law (Env r) :=
  (normal.toMeasure.prod (tree m)).toProbabilityMeasure

def rootVar (p : Parameters) (q : Grid r) : ℝ := p.t * (q 0).val
def lastVar (p : Parameters) (q : Grid r) : ℝ := p.t * (1 - (q (Fin.last r)).val)
def gaps (p : Parameters) (q : Grid r) : Fin r → ℝ :=
  fun i => p.t * ((q i.succ).val - (q i.castSucc).val)

def linear (d y : Fin r → ℝ) : ℝ := ∑ i, Real.sqrt (d i) * y i

def readout (p : Parameters) (q : Grid r) (x : ℝ) (z : Marks r ℝ)
    (α : Branches r) (e : ℝ) : ℝ :=
  Real.sqrt (rootVar p q) * x + linear (gaps p q) (pathMarks α z) +
    Real.sqrt (lastVar p q) * e

def oneDraw (p : Parameters) (q : Grid r) (D : Env r) : Law ℝ :=
  (D.2.1.toMeasure.prod normal.toMeasure).toProbabilityMeasure.map
    (fun u => readout p q D.1 D.2.2 u.1 u.2)

def mixture (p : Parameters) (m : Fin r → ℝ) (q : Grid r) : Law (Law ℝ) :=
  (environment m).map (oneDraw p q)

def leading (n : ℕ) (α : ℕ → Branches r) : Labels r n := fun i => α i.val

def observation (p : Parameters) (q : Grid r) (x : ℝ) (z : Marks r ℝ)
    (a : Labels r n) (e : Fin n → ℝ) : Fin n → ℝ :=
  fun j => readout p q x z (a j) (e j)

def gaussianInputs (r n : ℕ) : Law (ℝ × Marks r ℝ × (Fin n → ℝ)) :=
  (normal.toMeasure.prod ((markLaw (normals r)).toMeasure.prod
    (iid (Fin n)).toMeasure)).toProbabilityMeasure

def frozen (p : Parameters) (q : Grid r) (a : Labels r n) : Measure (Fin n → ℝ) :=
  (gaussianInputs r n).toMeasure.map (fun v => observation p q v.1 v.2.1 a v.2.2)

def blockKernel (p : Parameters) (n : ℕ) (R : Arr) : Measure (Fin n → ℝ) :=
  (blockNormal p R n).map (fun y i => y i)

def WeightMeasurableStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), Measurable (weights m)

def ObservationMeasurableStatement : Prop :=
  ∀ (p : Parameters) (r : ℕ) (q : Grid r),
    Measurable (fun v : ℝ × Marks r ℝ × Branches r × ℝ =>
      readout p q v.1 v.2.1 v.2.2.1 v.2.2.2) ∧
    ∀ n : ℕ, Measurable (fun v : ℝ × Marks r ℝ × Labels r n × (Fin n → ℝ) =>
      observation p q v.1 v.2.1 v.2.2.1 v.2.2.2)

def DrawMeasurableStatement : Prop :=
  ObservationMeasurableStatement →
  ∀ (p : Parameters) (r : ℕ) (q : Grid r), Measurable (oneDraw p q)

def BlocksStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (r : ℕ) (q : Grid r), AtomicGrid ν q →
    Measurable (weights (levels ν q)) ∧ Measurable (oneDraw p q) ∧
    GaussianBlocks p (rpc ν) (mixture p (levels ν q) q)

end Parisi.FiniteRecursion
