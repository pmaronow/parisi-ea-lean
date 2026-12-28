module
public import Parisi.Concentration.Statements.Milestones

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Local

def ConcMeanLimitStatement : Prop :=
  ∀ (n : ℕ) (Q : Law (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (Z : ℕ → (Fin n → ℝ) → ℝ), Integrable f Q.toMeasure → (∀ k, Continuous (Z k)) →
    (∀ k x, |Z k x| ≤ |f x| + 1) → (∀ x, Tendsto (fun k => Z k x) atTop (𝓝 (f x))) →
    Tendsto (fun k => ∫ x, Z k x ∂Q.toMeasure) atTop (𝓝 (∫ x, f x ∂Q.toMeasure))

def ConcFatouStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (P : Law X) (G : ℕ → X → ℝ) (H : X → ℝ) (C : ℝ),
    0 ≤ C → (∀ k x, 0 ≤ G k x) → (∀ k, Integrable (G k) P.toMeasure ∧
      (∫ x, G k x ∂P.toMeasure) ≤ C) →
    (∀ x, Tendsto (fun k => G k x) atTop (𝓝 (H x))) →
    Integrable H P.toMeasure ∧ (∫ x, H x ∂P.toMeasure) ≤ C

def ConcMGFLimitStatement : Prop :=
  ∀ (n : ℕ) (Q : Law (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (Z : ℕ → (Fin n → ℝ) → ℝ) (L : ℝ), Integrable f Q.toMeasure →
    (∀ k, Continuous (Z k)) → (∀ k x, |Z k x| ≤ |f x| + 1) →
    (∀ x, Tendsto (fun k => Z k x) atTop (𝓝 (f x))) →
    (∀ k, concMGF Q (Z k) L) → concMGF Q f L

def concUpper {X : Type} [MeasurableSpace X] (P : Law X) (f : X → ℝ) (L : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    P.toMeasure.real {x | t ≤ concCenter P f x} ≤ Real.exp (-(t ^ 2) / (2 * L ^ 2))

def ConcChernoffStatement : Prop :=
  ∀ (n : ℕ) (Q : Law (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) (L : ℝ), 0 < L →
    Integrable f Q.toMeasure → concMGF Q f L → concUpper Q f L

def ConcBothStatement : Prop :=
  ∀ (n : ℕ) (Q : Law (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) (L : ℝ),
    Integrable f Q.toMeasure → concUpper Q f L → concUpper Q (fun x => -f x) L →
    concTails Q f L

end Parisi
