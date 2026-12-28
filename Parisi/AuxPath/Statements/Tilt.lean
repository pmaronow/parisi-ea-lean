module
public import Parisi.Spatial.Path

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi

namespace AuxPath
variable {A : Type} [MeasurableSpace A]

def mass (μ : Law A) (m : ℝ) (f : A → ℝ) : ℝ :=
  ∫ y, Real.exp (m * f y) ∂μ.toMeasure

def logMean (μ : Law A) (m : ℝ) (f : A → ℝ) : ℝ :=
  Real.log (mass μ m f) / m

def tilt (μ : Law A) (m : ℝ) (f g : A → ℝ) : ℝ :=
  ∫ y, Real.exp (m * (f y - logMean μ m f)) * g y ∂μ.toMeasure

def regular (μ : Law A) (m : ℝ) (f : A → ℝ) : Prop :=
  Measurable f ∧ Integrable (fun y => Real.exp (m * f y)) μ.toMeasure

def jet (f g h : ℝ → ℝ) (b c : ℝ) : Prop :=
  ∀ t, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t ∧ |g t| ≤ b ∧ |h t| ≤ c

def family (μ : Law A) (m b c : ℝ) (f g h : ℝ → A → ℝ) : Prop :=
  0 < m ∧ m ≤ 1 ∧ 0 ≤ b ∧ 0 ≤ c ∧ regular μ m (f 0) ∧
  (∀ t, Measurable (f t) ∧ Measurable (g t) ∧ Measurable (h t)) ∧
  ∀ y, jet (fun t => f t y) (fun t => g t y) (fun t => h t y) b c

def numerator (μ : Law A) (m : ℝ) (f g : A → ℝ) : ℝ :=
  ∫ y, Real.exp (m * f y) * g y ∂μ.toMeasure

def rate (μ : Law A) (m : ℝ) (f g h : A → ℝ) : ℝ :=
  tilt μ m f h + m * (tilt μ m f (fun y => g y ^ 2) - tilt μ m f g ^ 2)

def derivatives (μ : Law A) (m : ℝ) (f g h : ℝ → A → ℝ) : Prop :=
  ∀ t, HasDerivAt (fun u => mass μ m (f u)) (m * numerator μ m (f t) (g t)) t ∧
    HasDerivAt (fun u => numerator μ m (f u) (g u))
      (numerator μ m (f t) (h t) + m * numerator μ m (f t) (fun y => g t y ^ 2)) t

def normalized (μ : Law A) (m : ℝ) (f : A → ℝ) : Prop :=
  0 < mass μ m f ∧
  Integrable (fun y => Real.exp (m * (f y - logMean μ m f))) μ.toMeasure ∧
  tilt μ m f (fun _ => 1) = 1 ∧ ∀ g, tilt μ m f g = numerator μ m f g / mass μ m f

end AuxPath
open AuxPath

def auxPathNormalizeStatement : Prop :=
  ∀ (A : Type) [MeasurableSpace A] (μ : Law A) (m : ℝ) (f : A → ℝ),
    0 < m → regular μ m f → normalized μ m f

def auxPathLocalDomStatement : Prop :=
  ∀ (A : Type) [MeasurableSpace A] (μ : Law A) (m b c : ℝ) (f g h : ℝ → A → ℝ),
    family μ m b c f g h → ∀ t : ℝ, ∃ D : A → ℝ, Integrable D μ.toMeasure ∧
      ∀ u : ℝ, |u - t| ≤ 1 → ∀ y, Real.exp (m * f u y) ≤ D y

def auxPathIntegralJetStatement : Prop :=
  auxPathLocalDomStatement →
  ∀ (A : Type) [MeasurableSpace A] (μ : Law A) (m b c : ℝ) (f g h : ℝ → A → ℝ),
    family μ m b c f g h → (∀ t, regular μ m (f t)) ∧ derivatives μ m f g h

def auxPathQuotientStatement : Prop :=
  ∀ (A : Type) [MeasurableSpace A] (μ : Law A) (m : ℝ) (f g h : ℝ → A → ℝ),
    0 < m → (∀ t, normalized μ m (f t)) → derivatives μ m f g h →
    ∀ t, HasDerivAt (fun u => logMean μ m (f u)) (tilt μ m (f t) (g t)) t ∧
      HasDerivAt (fun u => tilt μ m (f u) (g u)) (rate μ m (f t) (g t) (h t)) t

def auxPathTiltBoundsStatement : Prop :=
  ∀ (A : Type) [MeasurableSpace A] (μ : Law A) (m : ℝ) (f : A → ℝ),
    normalized μ m f → ∀ (g : A → ℝ) (b : ℝ), Measurable g → (∀ y, |g y| ≤ b) →
    Integrable (fun y => Real.exp (m * (f y - logMean μ m f)) * g y) μ.toMeasure ∧
    |tilt μ m f g| ≤ b

def auxPathRateBoundStatement : Prop :=
  auxPathTiltBoundsStatement →
  ∀ (A : Type) [MeasurableSpace A] (μ : Law A) (m b c : ℝ) (f g h : ℝ → A → ℝ),
    family μ m b c f g h → ∀ t, normalized μ m (f t) →
      |tilt μ m (f t) (g t)| ≤ b ∧ |rate μ m (f t) (g t) (h t)| ≤ c + 2 * b ^ 2

def auxPathTiltStatement : Prop :=
  ∀ (A : Type) [MeasurableSpace A] (μ : Law A) (m b c : ℝ) (f g h : ℝ → A → ℝ),
    family μ m b c f g h →
    (∀ t, regular μ m (f t) ∧ normalized μ m (f t)) ∧
    jet (fun t => logMean μ m (f t)) (fun t => tilt μ m (f t) (g t))
      (fun t => rate μ m (f t) (g t) (h t)) b (c + 2 * b ^ 2)

end Parisi
