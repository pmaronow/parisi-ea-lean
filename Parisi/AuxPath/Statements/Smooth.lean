module
public import Parisi.Local.Interface
public import Parisi.Spatial.Path
public import Mathlib.Analysis.Convex.Function

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Set MeasureTheory
open scoped ContDiff

section Bounds
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def auxPathSmBounded (F : E → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x, ‖iteratedFDeriv ℝ n F x‖ ≤ C

def auxPathSmRelative (W : E → ℝ) : Prop :=
  ContDiff ℝ ∞ W ∧ (∀ x, 0 < W x) ∧ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x, ‖iteratedFDeriv ℝ n W x‖ ≤ C * W x

variable {I : Type} [Fintype I]

def auxPathSmLocal (T : (I → ℝ) →L[ℝ] E) (W : E → ℝ) : Prop :=
  ∀ x : E, ∃ B : (I → ℝ) → ℝ, Integrable B (iid I).toMeasure ∧
    ∀ u ∈ Metric.ball x 1, ∀ y, W (u + T y) ≤ B y

def auxPathSmAvg (T : (I → ℝ) →L[ℝ] E) (W : E → ℝ) (x : E) : ℝ :=
  ∫ y, W (x + T y) ∂(iid I).toMeasure

def auxPathSmIntegrals (T : (I → ℝ) →L[ℝ] E) (W : E → ℝ) : Prop :=
  (∀ x, Integrable (fun y => W (x + T y)) (iid I).toMeasure) ∧
  ∀ (n : ℕ) (x : E),
    Integrable (fun y => iteratedFDeriv ℝ n W (x + T y)) (iid I).toMeasure

def auxPathSmDifferentiate (T : (I → ℝ) →L[ℝ] E) (W : E → ℝ) : Prop :=
  ∀ (n : ℕ) (x : E),
    HasFDerivAt (fun u => ∫ y, iteratedFDeriv ℝ n W (u + T y) ∂(iid I).toMeasure)
      (∫ y, fderiv ℝ (iteratedFDeriv ℝ n W) (x + T y) ∂(iid I).toMeasure) x

def auxPathSmOrders (T : (I → ℝ) →L[ℝ] E) (W : E → ℝ) : Prop :=
  ContDiff ℝ ∞ (auxPathSmAvg T W) ∧ ∀ (n : ℕ) (x : E),
    iteratedFDeriv ℝ n (auxPathSmAvg T W) x =
      ∫ y, iteratedFDeriv ℝ n W (x + T y) ∂(iid I).toMeasure
end Bounds

def auxPathSmExpStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ) (m : ℝ),
    auxPathSmBounded F → auxPathSmRelative (fun x => Real.exp (m * F x))

def auxPathSmRatioStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (D : ℝ), 1 ≤ D →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : E → ℝ) (x : E),
      ContDiff ℝ ∞ R → (∀ u, 0 < R u) → R x = 1 →
      (∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i R x‖ ≤ D ^ i) →
      ‖iteratedFDeriv ℝ n (fun u => Real.log (R u)) x‖ ≤ C

def auxPathSmLogStatement : Prop :=
  auxPathSmRatioStatement →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (W : E → ℝ) (m : ℝ),
    0 < m → auxPathSmRelative W → auxPathSmBounded (fun x => Real.log (W x) / m)

def auxPathSmEnvelopeStatement : Prop :=
  Contracts.GaussianStatement →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (I : Type) [Fintype I]
    (T : (I → ℝ) →L[ℝ] E) (F : E → ℝ) (m : ℝ),
    auxPathSmBounded F → auxPathSmLocal T (fun x => Real.exp (m * F x))

def auxPathSmTranslateStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (I : Type) [Fintype I] (T : (I → ℝ) →L[ℝ] E) (W : E → ℝ),
    auxPathSmRelative W → auxPathSmLocal T W → auxPathSmIntegrals T W

def auxPathSmUnderStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (I : Type) [Fintype I] (T : (I → ℝ) →L[ℝ] E) (W : E → ℝ),
    auxPathSmRelative W → auxPathSmLocal T W → auxPathSmIntegrals T W →
    auxPathSmDifferentiate T W

def auxPathSmIterateStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (I : Type) [Fintype I] (T : (I → ℝ) →L[ℝ] E) (W : E → ℝ),
    auxPathSmDifferentiate T W → auxPathSmOrders T W

def auxPathSmAverageStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (I : Type) [Fintype I] (T : (I → ℝ) →L[ℝ] E) (W : E → ℝ),
    auxPathSmRelative W → auxPathSmIntegrals T W → auxPathSmOrders T W →
    auxPathSmRelative (auxPathSmAvg T W)

def auxPathSmConvexStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Type) [MeasurableSpace A] (μ : Measure A) [NeZero μ] (F : A → E → ℝ)
    (m : ℝ), 0 < m → (∀ a, ConvexOn ℝ univ (F a)) →
    (∀ x, Integrable (fun a => Real.exp (m * F a x)) μ) →
    ConvexOn ℝ univ (fun x => Real.log (∫ a, Real.exp (m * F a x) ∂μ) / m)

def auxPathSmShiftConvexStatement : Prop :=
  auxPathSmConvexStatement →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (I : Type) [Fintype I]
    (T : (I → ℝ) →L[ℝ] E) (F : E → ℝ) (m : ℝ), 0 < m → ConvexOn ℝ univ F →
    (∀ x, Integrable (fun y => Real.exp (m * F (x + T y))) (iid I).toMeasure) →
    ConvexOn ℝ univ (fun x =>
      Real.log (auxPathSmAvg T (fun u => Real.exp (m * F u)) x) / m)

abbrev AuxPathSmSpace (d : Dim) (L : Side) := (Spin (Torus d L) → ℝ) × Vec d L

def auxPathSmPartition {d : Dim} {L : Side} (w : AuxPathSmSpace d L) : ℝ :=
  partition (fun σ => w.1 σ + twist (fun _ => 1) w.2 σ)

def auxPathSmTerminalStatement : Prop :=
  ∀ (d : Dim) (L : Side), auxPathSmRelative (auxPathSmPartition (d := d) (L := L))

def auxPathSmCountStatement : Prop :=
  auxPathSmConvexStatement → ∀ (d : Dim) (L : Side),
    ConvexOn ℝ univ (fun w : AuxPathSmSpace d L => Real.log (auxPathSmPartition w))

def auxPathSmBack (d : Dim) (L : Side) (s : ℝ) (j : ℕ) (w : AuxPathSmSpace d L) : ℝ :=
  backward w.1 s j w.2

def auxPathSmRate (d : Dim) (j : ℕ) : ℝ := ((levels d : ℝ) - (j+1 : ℕ)) / levels d

def auxPathSmLiftStatement : Prop :=
  ∀ (d : Dim) (L : Side) (s : ℝ) (j : ℕ), j < depth d →
    0 < auxPathSmRate d j ∧
    ∃ T : Vec d L →L[ℝ] AuxPathSmSpace d L,
      (∀ (w : AuxPathSmSpace d L) (y : Vec d L),
        w + T y = (w.1, fun a => w.2 a + s * Real.sqrt (delta d) * y a)) ∧
      auxPathSmBack d L s (j+1) = fun w =>
        Real.log (auxPathSmAvg T (fun u =>
          Real.exp (auxPathSmRate d j * auxPathSmBack d L s j u)) w) / auxPathSmRate d j

def auxPathSmJoint (d : Dim) (L : Side) (s : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ depth d →
    auxPathSmBounded (auxPathSmBack d L s j) ∧ ConvexOn ℝ univ (auxPathSmBack d L s j)

def auxPathSmLinearMaps (p : Parameters) (d : Dim) (L : Side) (s : ℝ) : Prop :=
  (∀ k : ℕ, ∃ A : (Inputs d L → ℝ) →L[ℝ] AuxPathSmSpace d L,
    ∀ z, A z = (profileEnergy p (torusK d L) (noisePart z),
      fun a => s * pathAt (pathPart z) k a)) ∧
  ∀ σ : Spin (Torus d L), ∃ b : (Inputs d L → ℝ) →L[ℝ] ℝ, ∀ z,
    b z = profileEnergy p (torusK d L) (noisePart z) σ +
      twist (fun _ => s) (pathAt (pathPart z) (depth d)) σ

def auxPathSmLinearStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (s : ℝ), auxPathSmLinearMaps p d L s

def auxPathSmSumStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (s : ℝ), auxPathSmJoint d L s →
    auxPathSmLinearMaps p d L s → ∀ σ : Spin (Torus d L),
      ContDiff ℝ ∞ (fun z => -pathLog p s z σ) ∧
      ConvexOn ℝ univ (fun z => -pathLog p s z σ)

def auxPathSmTangentStatement : Prop :=
  Contracts.GaussianStatement → ∀ (I : Type) [Fintype I] (F : (I → ℝ) → ℝ),
    ContDiff ℝ ∞ (fun z => -F z) → ConvexOn ℝ univ (fun z => -F z) →
    Integrable (fun z => Real.exp (F z)) (iid I).toMeasure

def auxPathSmQuadraticStatement : Prop :=
  ∀ (I : Type) [Fintype I] (z v : I → ℝ),
    deriv (deriv (fun t : ℝ => (∑ i, ((z + t • v) i) ^ 2) / 2)) 0 = ∑ i, v i ^ 2

def auxPathSmPotentialStatement : Prop :=
  auxPathSmQuadraticStatement → ∀ (I : Type) [Fintype I] (F : (I → ℝ) → ℝ),
    ContDiff ℝ ∞ (fun z => -F z) → ConvexOn ℝ univ (fun z => -F z) →
    ContDiff ℝ ∞ (fun z => (∑ i, z i ^ 2) / 2 - F z) ∧
    ∀ z v : I → ℝ, (∑ i, v i ^ 2) ≤
      deriv (deriv (fun t : ℝ => (∑ i, ((z + t • v) i) ^ 2) / 2 - F (z + t • v))) 0

end Parisi
