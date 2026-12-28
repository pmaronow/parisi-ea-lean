module
public import Parisi.Cascade.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

abbrev CaVec (m : ℕ) := Fin m → ℝ

def caAvg {n : ℕ} (x : CaVec n) : ℝ := (∑ i, x i) / n

def caU (h x : ℝ) : ℝ := Real.cosh (h+x) / Real.cosh h

def caM {n : ℕ} (h : ℝ) (y : CaVec n) : ℝ := caAvg fun i => caU h (y i)

def caF {n : ℕ} (h : ℝ) (y : CaVec n) : ℝ :=
  Real.log ((∑ i, 2 * Real.cosh (h + y i)) / n)

def caPick {n m : ℕ} (r : Fin n → Fin m) (y : CaVec m) : CaVec n := fun i => y (r i)

def caK (v : ℝ) : ℝ := 2 * Real.exp (2*v)

def caExps {m : ℕ} (μ : Measure (CaVec m)) (v : ℝ) : Prop :=
  ∀ (i : Fin m) (s : ℝ), Integrable (fun y => Real.exp (s * y i)) μ ∧
    (∫ y, Real.exp (s * y i) ∂μ) ≤ Real.exp (s^2 * v / 2)

def caSq {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (K : ℝ) : Prop :=
  Integrable (fun y => f y ^ 2) μ ∧ (∫ y, f y ^ 2 ∂μ) ≤ K

def caBoth {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (K : ℝ) : Prop :=
  Measurable f ∧ (∀ y, 0 < f y) ∧ caSq μ f K ∧ caSq μ (fun y => (f y)⁻¹) K

def caCoord {m : ℕ} (μ : Measure (CaVec m)) (h K : ℝ) : Prop :=
  ∀ i : Fin m, caBoth μ (fun y => caU h (y i)) K

def caRatioStatement : Prop :=
  ∀ h x : ℝ, Real.exp (-|x|) ≤ caU h x ∧ caU h x ≤ Real.exp |x|

def caCoordinateStatement : Prop :=
  caRatioStatement →
    ∀ (m : ℕ) (μ : Measure (CaVec m)) (v : ℝ), caExps μ v →
      ∀ h, caCoord μ h (caK v)

def caReciprocalStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ x : CaVec n, (∀ i, 0 < x i) →
    0 < caAvg x ∧ (caAvg x)⁻¹ ≤ caAvg (fun i => (x i)⁻¹)

def caJensenStatement : Prop :=
  caReciprocalStatement →
    ∀ (n : ℕ), 0 < n → ∀ x : CaVec n, (∀ i, 0 < x i) →
      0 < caAvg x ∧ caAvg x ^ 2 ≤ caAvg (fun i => x i ^ 2) ∧
        ((caAvg x)⁻¹)^2 ≤ caAvg (fun i => ((x i)⁻¹)^2)

def caAvgBoundStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (K : ℝ) (n : ℕ), 0 < n →
    ∀ (f : Fin n → X → ℝ) (g : X → ℝ), Measurable g →
      (∀ i, caSq μ (f i) K) → (∀ y, g y ^ 2 ≤ caAvg (fun i => f i y ^ 2)) →
      caSq μ g K

def caEmpiricalStatement : Prop :=
  caReciprocalStatement → caJensenStatement → caAvgBoundStatement →
    ∀ (m : ℕ) (μ : Measure (CaVec m)) (h K : ℝ), caCoord μ h K →
      ∀ (n : ℕ), 0 < n → ∀ r : Fin n → Fin m,
        caBoth μ (fun y => caM h (caPick r y)) K

def caMomentsStatement : Prop :=
  ∀ (m : ℕ) (μ : Measure (CaVec m)) (v : ℝ), caExps μ v →
    ∀ h, caCoord μ h (caK v) ∧ ∀ (n : ℕ), 0 < n → ∀ r : Fin n → Fin m,
      caBoth μ (fun y => caM h (caPick r y)) (caK v)

def caFactorLogStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ h (y : CaVec n),
    caF h y = terminal h + Real.log (caM h y)

def caLogIntStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (K : ℝ), caBoth μ f K → Integrable (fun y => Real.log (f y)) μ

def caSampleIntStatement : Prop :=
  caFactorLogStatement → caLogIntStatement →
    ∀ (n : ℕ), 0 < n → ∀ (μ : Measure (CaVec n)) [IsProbabilityMeasure μ]
      (h K : ℝ), caBoth μ (caM h) K → Integrable (caF h) μ ∧
        (∫ y, caF h y ∂μ) = terminal h + ∫ y, Real.log (caM h y) ∂μ

def caSampleStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (μ : Measure (CaVec n)) [IsProbabilityMeasure μ]
    (v : ℝ), caExps μ v → ∀ h, Integrable (caF h) μ ∧
      (∫ y, caF h y ∂μ) = terminal h + ∫ y, Real.log (caM h y) ∂μ

end Parisi
