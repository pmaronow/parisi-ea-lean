module
public import Parisi.AuxPath.Statements.Density
public import Parisi.AuxPath.Statements.IPOutput
public import Parisi.Cascade.Interface
public import Parisi.Spatial.Interface
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial

namespace AuxPath

variable {d : Dim} {L : Side}

def sampBudget (d : Dim) (L : Side) (s : ℝ) (y : Vec d L) : ℝ :=
  |s * Real.sqrt (delta d)| * (1 + ∑ x, |y x|)

def sampPart (H : Cube d L → ℝ) (s : ℝ) (F : Pay d L (depth d)) (t : ℝ)
    (τ : Tree d L) (α : Leaves d) : ℝ :=
  partition (fun σ => H σ + twist (fun _ => s) (leafField τ α) σ +
    t * F (Cascade.pathMarks α τ.2) σ)

def sampLog (H : Cube d L → ℝ) (s : ℝ) (F : Pay d L (depth d)) (t : ℝ)
    (τ : Tree d L) : ℝ :=
  Real.log (∫ α, sampPart H s F t τ α ∂τ.1.toMeasure)

def sampAnswer (H : Cube d L → ℝ) (s : ℝ) (F : Pay d L (depth d)) (τ : Tree d L) : ℝ :=
  (∫ α, ∑ σ, Real.exp (H σ + twist (fun _ => s) (leafField τ α) σ) *
    F (Cascade.pathMarks α τ.2) σ ∂τ.1.toMeasure) /
  (∫ α, partition (fun σ => H σ + twist (fun _ => s) (leafField τ α) σ) ∂τ.1.toMeasure)

def sampObservable (p : Parameters) (s : ℝ) (F : Noise (Torus d L) → Pay d L (depth d))
    (env : Env d L) : ℝ :=
  sampAnswer (profileEnergy p (torusK d L) env.1) s (F env.1) env.2

end AuxPath
open AuxPath

def auxPathSampSpinStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Spin V → ℝ) (B : ℝ),
    (∀ σ, |E σ| ≤ B) →
    0 < partition E ∧ |Real.log (partition E)| ≤ Real.log (Fintype.card (Spin V)) + B

def auxPathSampGrowthStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Cube d L → ℝ) (s : ℝ) (F : Pay d L (depth d)),
    allowed F 1 → ∀ t : ℝ, ∃ A : ℝ, ∀ (w : Spatial.Path d L) (σ : Cube d L),
      |endEnergy H (posAt s 0 w (depth d)) σ + t * F w σ| ≤
        A + ∑ i, sampBudget d L s (w i)

def auxPathSampEnvelopeStatement : Prop :=
  auxPathSampSpinStatement → auxPathSampGrowthStatement → Contracts.GaussianStatement →
  ∀ (d : Dim) (L : Side) (H : Cube d L → ℝ) (s : ℝ) (F : Pay d L (depth d)),
    allowed F 1 → ∀ t : ℝ,
      Cascade.MarkEnvelope (fun _ => iid (Torus d L)) (payout H s 0 F t)

def auxPathSampAlignStatement : Prop :=
  ∀ (d : Dim) (L : Side),
    (fun i : Fin (depth d) => m d (depth d - i.val)) = exponent d ∧
    ∀ (H : Cube d L → ℝ) (s : ℝ) (F : Pay d L (depth d)) (t : ℝ) (τ : Tree d L)
      (α : Leaves d), Real.exp (payout H s 0 F t (Cascade.pathMarks α τ.2)) =
        sampPart H s F t τ α

def auxPathSampMarkedStatement : Prop :=
  auxPathSampAlignStatement → Contracts.CascadeMarkingStatement →
  ∀ (d : Dim) (L : Side), Cascade.ValidLevels (exponent d) →
    ∀ (H : Cube d L → ℝ) (s : ℝ) (F : Pay d L (depth d)) (t : ℝ),
      Cascade.MarkEnvelope (fun _ => iid (Torus d L)) (payout H s 0 F t) →
      (∀ᵐ τ ∂treeLaw d L, Integrable (sampPart H s F t τ) τ.1.toMeasure ∧
        0 < ∫ α, sampPart H s F t τ α ∂τ.1.toMeasure) ∧
      Integrable (sampLog H s F t) (treeLaw d L) ∧
      (∫ τ, sampLog H s F t τ ∂treeLaw d L) = curve H s 0 F t

def auxPathSampMeasStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (s : ℝ)
    (F : Noise (Torus d L) → Pay d L (depth d)), testOK F 1 →
      Measurable (sampObservable p s F)

def auxPathSampUnitStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Cube d L → ℝ) (s : ℝ) (F : Pay d L (depth d)),
    allowed F 1 → ∀ τ : Tree d L,
    Integrable (sampPart H s F 0 τ) τ.1.toMeasure →
    0 < (∫ α, sampPart H s F 0 τ α ∂τ.1.toMeasure) →
    Integrable (fun α => ∑ σ, Real.exp (H σ + twist (fun _ => s) (leafField τ α) σ) *
      F (Cascade.pathMarks α τ.2) σ) τ.1.toMeasure ∧ |sampAnswer H s F τ| ≤ 1

def auxPathSampFubiniStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (s : ℝ)
    (F : Noise (Torus d L) → Pay d L (depth d)),
    Measurable (sampObservable p s F) →
    (∀ z : Noise (Torus d L), ∀ᵐ τ ∂treeLaw d L, |sampObservable p s F (z,τ)| ≤ 1) →
    Integrable (sampObservable p s F) (ambient d L) ∧
    leafMean p s F =
      ∫ z, (∫ τ, sampObservable p s F (z,τ) ∂treeLaw d L) ∂(iid (Features (Torus d L))).toMeasure

def auxPathSamplingStatement : Prop :=
  Contracts.AuxKernelStatement → Contracts.CascadeMarkingStatement → Contracts.GaussianStatement →
  auxPathIPDerivativeStatement → auxPathWalkStatement → auxPathAverageStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), analytic d L →
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ F : Noise (Torus d L) → Spatial.Path d L → Spin (Torus d L) → ℝ,
      Measurable (fun w : Noise (Torus d L) × Spatial.Path d L × Spin (Torus d L) =>
        F w.1 w.2.1 w.2.2) → (∀ env z σ, |F env z σ| ≤ 1) →
      leafMean p s F = pathMean p s (fun z => F (noisePart z) (pathPart z))

end Parisi
