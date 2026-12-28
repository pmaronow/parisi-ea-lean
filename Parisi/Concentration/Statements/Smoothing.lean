module
public import Parisi.Concentration.Statements.Milestones

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace Parisi
open Local

def concClip {X : Type} (k : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  min (max (f x) (-(k : ℝ))) (k : ℝ)

def concAverage {n : ℕ} (ρ f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ y, ρ y * f (x - y)

def concKernel {n : ℕ} (ρ : (Fin n → ℝ) → ℝ) : Prop :=
  Continuous ρ ∧ HasCompactSupport ρ ∧ (∀ y, 0 ≤ ρ y) ∧
    Integrable ρ volume ∧ (∫ y, ρ y) = 1

def ConcUniformStatement : Prop :=
  ∀ (I : Type) [Fintype I] (f : (I → ℝ) → ℝ) (L : ℝ), lip L f → UniformContinuous f

def ConcClipStatement : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L : ℝ), lip L f → ∀ k : ℕ,
    lip L (concClip k f) ∧ ∀ x, |concClip k f x| ≤ min |f x| (k : ℝ)

def ConcKernelStatement : Prop :=
  ∀ (n : ℕ) (u : (Fin n → ℝ) → ℝ), UniformContinuous u → ∀ ε : ℝ, 0 < ε →
    ∃ ρ, concKernel ρ ∧ ContDiff ℝ ∞ (concAverage ρ u) ∧
      ∀ x, |concAverage ρ u x - u x| ≤ ε

def ConcAverageLipStatement : Prop :=
  ∀ (n : ℕ) (ρ u : (Fin n → ℝ) → ℝ) (L : ℝ),
    concKernel ρ → Continuous u → lip L u → lip L (concAverage ρ u)

def ConcSmoothStepStatement : Prop :=
  ∀ (n : ℕ) (u : (Fin n → ℝ) → ℝ) (L : ℝ), lip L u → ∀ ε : ℝ, 0 < ε →
    ∃ Z, ContDiff ℝ ∞ Z ∧ lip L Z ∧ ∀ x, |Z x - u x| ≤ ε

def ConcClipLimitStatement : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (Z : ℕ → (Fin n → ℝ) → ℝ),
    (∀ k x, |concClip k f x| ≤ min |f x| (k : ℝ)) →
    (∀ k x, |Z k x - concClip k f x| ≤ 1 / ((k : ℝ) + 1)) →
    (∀ k, concBounded (Z k)) ∧ (∀ k x, |Z k x| ≤ |f x| + 1) ∧
    ∀ x, Tendsto (fun k => Z k x) atTop (𝓝 (f x))

end Parisi
