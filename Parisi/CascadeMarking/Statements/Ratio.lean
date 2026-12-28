module
public import Parisi.CascadeMarking.Statements.Coordinates
public import Parisi.CascadeMarking.Statements.Moments

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade OAI.IsingPerceptron
open scoped ENNReal
namespace Parisi.CascadeMarking

variable {r : ℕ} {b : ℕ → ℝ} {T : Type}

def CarriesWeights (P : Packing r b) : Prop :=
  ∀ ω, 0 < totalMass (cut r b) ω → totalMass (cut r b) ω < ∞ →
    MeasurePreserving P.leaf (weights (cut r b) ω).toMeasure (labeledLeafLaw r (P.tree ω))

def project (r : ℕ) (b : ℕ → ℝ) (p : Forest r × Marks r T) : Law (Branches r) × Marks r T :=
  (weights (cut r b) p.1, p.2)

variable [MeasurableSpace T] [Nonempty T]

def ratio (r : ℕ) (b : ℕ → ℝ) (μ : ℕ → Law T) (X : (Fin r → T) → ℝ)
    (s : Fin r → T) (t : NoiseTree T r) : ℝ :=
  (noiseTreeFactor r b μ (value r b μ X) (writeMark r) s t).toReal /
    (noiseTreeTotal T r t).toReal

def leafIntegral (r : ℕ) (b : ℕ → ℝ) (μ : ℕ → Law T) (X : (Fin r → T) → ℝ)
    (s : Fin r → T) (t : NoiseTree T r) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (Real.exp (noiseLeafTerminal r (value r b μ X) (writeMark r) s v))
    ∂noiseLeafKernel T r t

def FactorStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] [Nonempty T] (b : ℕ → ℝ) (μ : ℕ → Law T)
    (X : (Fin r → T) → ℝ), ValidLevels (cut r b) → Ready r b μ X →
    ∀ s : Fin r → T, ∀ᵐ t ∂(noiseCascadeLaw T r b μ).toMeasure,
      GoodNoiseTree T r t ∧ (0 < noiseTreeTotal T r t ∧ noiseTreeTotal T r t < ∞) ∧
        ratio r b μ X s t = (leafIntegral r b μ X s t).toReal

def LeafKernelStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] [Nonempty T] (b : ℕ → ℝ) (P : Packing r b),
    CarriesWeights P → ∀ p : Forest r × Marks r T,
    (0 < totalMass (cut r b) p.1 ∧ totalMass (cut r b) p.1 < ∞) →
    GoodNoiseTree T r (joined P p) →
    (0 < noiseTreeTotal T r (joined P p) ∧ noiseTreeTotal T r (joined P p) < ∞) →
    MeasurePreserving (readLeaf P p) (weights (cut r b) p.1).toMeasure
      (noiseLeafKernel T r (joined P p))

def KernelMeanStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] [Nonempty T] (b : ℕ → ℝ) (μ : ℕ → Law T)
    (X : (Fin r → T) → ℝ), Ready r b μ X →
    ∀ (s : Fin r → T) (P : Packing r b) (p : Forest r × Marks r T),
    GoodSection X (project r b p) →
    MeasurePreserving (readLeaf P p) (weights (cut r b) p.1).toMeasure
      (noiseLeafKernel T r (joined P p)) →
    (∀ α, noiseLeafTerminal r (value r b μ X) (writeMark r) s (readLeaf P p α) =
      X (pathMarks α p.2)) →
    (leafIntegral r b μ X s (joined P p)).toReal = markedSum X (weights (cut r b) p.1) p.2

def RatioStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] [Nonempty T] (b : ℕ → ℝ) (μ : ℕ → Law T)
    (X : (Fin r → T) → ℝ), ValidLevels (cut r b) → Ready r b μ X →
    ∀ (s : Fin r → T) (P : Packing r b), CarriesWeights P →
    MeasurePreserving (joined P) (source r b μ) (noiseCascadeLaw T r b μ).toMeasure →
    (∀ᵐ ω ∂(forestLaw (cut r b)).toMeasure, 0 < totalMass (cut r b) ω ∧ totalMass (cut r b) ω < ∞) →
    (∀ᵐ p ∂source r b μ, GoodSection X (project r b p)) →
    ∀ᵐ p ∂source r b μ, ratio r b μ X s (joined P p) = markedSum X (weights (cut r b) p.1) p.2

def NoiseLogStatement : Prop :=
  ∀ (r : ℕ) (T : Type) [MeasurableSpace T] [Nonempty T] (b : ℕ → ℝ) (μ : ℕ → Law T)
    (X : (Fin r → T) → ℝ), ValidLevels (cut r b) → Ready r b μ X →
    ∀ s : Fin r → T,
      Integrable (fun t => Real.log (ratio r b μ X s t)) (noiseCascadeLaw T r b μ).toMeasure ∧
      (∫ t, Real.log (ratio r b μ X s t) ∂(noiseCascadeLaw T r b μ).toMeasure) =
        markRec r (cut r b) (cut r μ) X

end Parisi.CascadeMarking
