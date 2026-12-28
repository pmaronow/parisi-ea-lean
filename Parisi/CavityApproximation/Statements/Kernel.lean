module
public import Parisi.CavityApproximation.Statements.Moments

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

def caCov {C : ℝ} (p : Parameters) (n : ℕ) (R : Overlaps C) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => p.t * (R i.val j.val).val

def caRead {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : CaVec n := fun i => y i

def caKernel {C : ℝ} (p : Parameters) (n : ℕ) (R : Overlaps C) : Measure (CaVec n) :=
  (blockNormal p R n).map caRead

def caMix {C : ℝ} (p : Parameters) (P : Law (Overlaps C)) (n : ℕ) : Measure (CaVec n) :=
  P.toMeasure.bind (caKernel p n)

def caRotate {C : ℝ} (e : Equiv.Perm ℕ) (R : Overlaps C) : Overlaps C :=
  fun i j => R (e i) (e j)

def caAct {m n : ℕ} (B : Fin n → CaVec m) (z : CaVec m) : CaVec n :=
  fun i => ∑ j, B i j * z j

def caRows {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → CaVec m) : Prop :=
  ∀ i k, (∑ j, B i j * B k j) = A i k

def caCovarianceStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (n : ℕ),
    Continuous (caCov (C := C) p n) ∧ ∀ R : Overlaps C, Gram R →
      (caCov p n R).PosSemidef ∧ ∀ i, caCov p n R i i ≤ p.t*C

def caKernelMeasStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (n : ℕ), Continuous (caCov (C := C) p n) →
    Measurable (caRead (n := n)) ∧ Measurable (fun R : Overlaps C => blockNormal p R n) ∧
    Measurable (caKernel (C := C) p n) ∧ (∀ R : Overlaps C, IsProbabilityMeasure (caKernel p n R))

def caKernelFactsStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (n : ℕ),
    Measurable (caRead (n := n)) ∧ Measurable (fun R : Overlaps C => blockNormal p R n) ∧
    Measurable (caKernel (C := C) p n) ∧ (∀ R : Overlaps C, IsProbabilityMeasure (caKernel p n R)) ∧
    ∀ P : Law (Overlaps C), IsProbabilityMeasure (caMix p P n)

def caMarginalStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (n : ℕ) (R : Overlaps C), (caCov p n R).PosSemidef →
    ∀ i : Fin n, (caKernel p n R).map (fun y => y i) =
      gaussianReal 0 (caCov p n R i i).toNNReal

def caMGFStatement : Prop :=
  ∀ (n : ℕ) (μ : Measure (CaVec n)) (i : Fin n) (a v : ℝ), 0 ≤ a → a ≤ v →
    μ.map (fun y => y i) = gaussianReal 0 a.toNNReal →
    ∀ s : ℝ, Integrable (fun y => Real.exp (s * y i)) μ ∧
      (∫ y, Real.exp (s * y i) ∂μ) ≤ Real.exp (s^2 * v / 2)

def caBindBoundStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (P : Law X)
    (k : X → Measure Y), Measurable k → (∀ x, IsProbabilityMeasure (k x)) →
    ∀ (f : Y → ℝ), Measurable f → (∀ y, 0 ≤ f y) → ∀ b : ℝ, 0 ≤ b →
      (∀ᵐ x ∂P.toMeasure, Integrable f (k x) ∧ (∫ y, f y ∂k x) ≤ b) →
        Integrable f (P.toMeasure.bind k) ∧ (∫ y, f y ∂P.toMeasure.bind k) ≤ b

def caExpStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → ∀ P : Law (Overlaps C), GramLaw P →
    ∀ n, caExps (caMix p P n) (p.t*C)

def caBindIntegralStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (P : Law X)
    (k : X → Measure Y), Measurable k → (∀ x, IsProbabilityMeasure (k x)) →
    ∀ f : Y → ℝ, Integrable f (P.toMeasure.bind k) →
      (∀ᵐ x ∂P.toMeasure, Integrable f (k x)) ∧
      Integrable (fun x => ∫ y, f y ∂k x) P.toMeasure ∧
      (∫ y, f y ∂P.toMeasure.bind k) = ∫ x, ∫ y, f y ∂k x ∂P.toMeasure

def caRepresentationStatement : Prop :=
  caBindIntegralStatement → caKernelFactsStatement →
    ∀ (p : Parameters) (C : ℝ) (P : Law (Overlaps C)) (n : ℕ) (h : ℝ),
      Integrable (caF h) (caMix p P n) →
      (∀ᵐ R ∂P.toMeasure, Integrable (fun y => caF h (caRead y)) (blockNormal p R n)) ∧
      Integrable (fun R => ∫ y, caF h (caRead y) ∂blockNormal p R n) P.toMeasure ∧
      cavityN p P n h = ∫ y, caF h y ∂caMix p P n

def caValuesStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → ∀ P : Law (Overlaps C), GramLaw P →
    ∀ (n : ℕ), 0 < n → ∀ h,
      Integrable (caF h) (caMix p P n) ∧
      (∀ᵐ R ∂P.toMeasure, Integrable (fun y => caF h (caRead y)) (blockNormal p R n)) ∧
      Integrable (fun R => ∫ y, caF h (caRead y) ∂blockNormal p R n) P.toMeasure ∧
      cavityN p P n h = (∫ y, caF h y ∂caMix p P n) ∧
      cavityN p P n h = terminal h + ∫ y, Real.log (caM h y) ∂caMix p P n

end Parisi
