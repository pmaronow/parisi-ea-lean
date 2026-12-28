module
public import Parisi.Core.Base
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.Cascade

abbrev Branches (r : ℕ) := Fin r → ℕ
abbrev Cloud := ℕ → ℕ × (ℕ → ℝ)
abbrev Forest (r : ℕ) := ∀ i : Fin r, Branches i.val → Cloud
abbrev Marks (r : ℕ) (T : Type) := ∀ i : Fin r, Branches (i.val + 1) → T

variable {r : ℕ} {T : Type}

def ValidLevels (m : Fin r → ℝ) : Prop :=
  StrictMono m ∧ ∀ i, m i ∈ Ioo (0 : ℝ) 1

def parentPath (α : Branches r) (i : Fin r) : Branches i.val :=
  fun j => α ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

def child (α : Branches r) (i : Fin r) : Branches (i.val + 1) :=
  fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩

def pathMarks (α : Branches r) (marks : Marks r T) : Fin r → T :=
  fun i => marks i (child α i)

def markLaw [MeasurableSpace T] (ν : Fin r → Law T) : Law (Marks r T) :=
  (Measure.infinitePi fun i : Fin r =>
    Measure.infinitePi fun _ : Branches (i.val + 1) => (ν i).toMeasure).toProbabilityMeasure

def intensity (a : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (if 0 < x then a * Real.rpow x (-1-a) else 0)

instance (a : ℝ) : SFinite (intensity a) := by
  unfold intensity
  infer_instance

def cell (a : ℝ) (n : ℕ) : FiniteMeasure ℝ :=
  ⟨sfiniteSeq (intensity a) n, inferInstance⟩

def arrivals (a : ℝ) : Law Cloud :=
  (Measure.infinitePi fun n : ℕ =>
    (poissonMeasure (cell a n).mass).prod
      (Measure.infinitePi fun _ : ℕ => (cell a n).normalize.toMeasure)).toProbabilityMeasure

def forestLaw (m : Fin r → ℝ) : Law (Forest r) :=
  (Measure.infinitePi fun i : Fin r =>
    Measure.infinitePi fun _ : Branches i.val => (arrivals (m i)).toMeasure).toProbabilityMeasure

def jump (e : Cloud) (j : ℕ) : ℝ≥0∞ :=
  let u := Nat.unpair j
  if u.2 < (e u.1).1 then ENNReal.ofReal (max ((e u.1).2 u.2) 0) else 0

def leafMass (_m : Fin r → ℝ) (ω : Forest r) (α : Branches r) : ℝ≥0∞ :=
  ∏ i, jump (ω i (parentPath α i)) (α i)

def totalMass (m : Fin r → ℝ) (ω : Forest r) : ℝ≥0∞ :=
  ∑' α, leafMass m ω α

def weights (m : Fin r → ℝ) (ω : Forest r) : Law (Branches r) :=
  if h : totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ∞ then
    (PMF.normalize (leafMass m ω) h.1 h.2).toMeasure.toProbabilityMeasure
  else diracProba (fun _ => 0)

def weightLaw (m : Fin r → ℝ) : Law (Law (Branches r)) :=
  (forestLaw m).map (weights m)

def markRec [MeasurableSpace T] :
    (r : ℕ) → (Fin r → ℝ) → (Fin r → Law T) → ((Fin r → T) → ℝ) → ℝ
  | 0, _, _, X => X Fin.elim0
  | r+1, m, ν, X =>
    Real.log (∫ y, Real.exp (m 0 *
      markRec r (Fin.tail m) (Fin.tail ν) (fun z => X (Fin.cons y z)))
      ∂(ν 0).toMeasure) / m 0

def markedSum (X : (Fin r → T) → ℝ) (w : Law (Branches r)) (z : Marks r T) : ℝ :=
  ∫ α, Real.exp (X (pathMarks α z)) ∂w.toMeasure

def markedLaw [MeasurableSpace T] (m : Fin r → ℝ) (ν : Fin r → Law T) :
    Measure (Law (Branches r) × Marks r T) :=
  (weightLaw m).toMeasure.prod (markLaw ν).toMeasure

def blockNormal {C : ℝ} (p : Parameters) (R : Overlaps C) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (Matrix.of fun i j : Fin n => p.t * (R i.val j.val).val)

def cavityN {C : ℝ} (p : Parameters) (P : Law (Overlaps C)) (n : ℕ) (h : ℝ) : ℝ :=
  ∫ R, ∫ y, Real.log ((∑ i, 2 * Real.cosh (h + y i)) / n) ∂blockNormal p R n
    ∂P.toMeasure

def cavityI {C : ℝ} (p : Parameters) (P : Law (Overlaps C)) (h : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => cavityN p P n h)

def mix (μ ν : OrderLaw) (θ : UnitQ) : OrderLaw :=
  ⟨ENNReal.ofReal (1 - θ.val) • μ.toMeasure + ENNReal.ofReal θ.val • ν.toMeasure, by
    constructor
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr θ.property.2) θ.property.1,
      sub_add_cancel, ENNReal.ofReal_one]⟩

end Parisi.Cascade
