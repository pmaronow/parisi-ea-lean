module
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Main

def WTComparisonLimitStatement : Prop :=
  ∀ (a b S : Dim → ℝ) (z : ℝ), Tendsto b atTop (𝓝 z) → Tendsto S atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ d, |a d - b d| ≤ ε + C * S d) →
    Tendsto a atTop (𝓝 z)

def WTSelectedLocalStatement : Prop :=
  ∀ (p : Parameters) (Λ : Law Arr), LocalLaw p Λ →
    ∀ (k n : ℕ) (f : C(Fin k → Block 1 n, ℝ)) (L : Dim → Side) (x : ∀ d, Torus d (L d)),
      Tendsto (fun d => average (finite p d (L d))
        (fun σ => f fun _ => block n (window (neighbors (x d)) σ))) atTop
        (𝓝 (∫ R, f (fun _ => block n R) ∂Λ.toMeasure))

def WTSumLimitStatement : Prop :=
  ∀ (p : Parameters) (k n : ℕ) (L : Dim → Side) (A : ∀ d, Fin k → Window (Torus d (L d)))
    (x : ∀ d, Torus d (L d)),
    (∀ l i j, Tendsto (fun d => centerError p (A d l) (x d) i j) atTop (𝓝 0)) →
    Tendsto (fun d => ∑ s : Fin k × Fin n × Fin n,
      centerError p (A d s.1) (x d) s.2.1.val s.2.2.val) atTop (𝓝 0)

def WTBlockLimitStatement : Prop :=
  ∀ (p : Parameters) (Λ : Law Arr), LocalLaw p Λ →
    ∀ {k : ℕ} (L : Dim → Side) (A : ∀ d, Fin k → Window (Torus d (L d))),
      CloseWindows p L A → ∀ (n : ℕ) (f : C(Fin k → Block 1 n, ℝ)),
        Tendsto (fun d => average (finite p d (L d))
          (fun σ => f fun l => block n (window (A d l) σ))) atTop
          (𝓝 (∫ R, f (fun _ => block n R) ∂Λ.toMeasure))

end Parisi
