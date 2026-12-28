module
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Parisi.Main

def vsWindowTestStatement : Prop :=
  ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
    (k : ℕ) (A : ∀ d, Fin k → Window (S d)) (Λ : Law Arr),
    jointConvergence P A Λ →
    ∀ (i : Fin k) (g : C(Arr, ℝ)) (z : ∀ d, Law (Spin (S d)) → ℝ),
      (∀ d, Integrable (z d) (P d).toMeasure) →
      (∀ d G, z d G = ∫ σ, g (window (A d i) σ) ∂(replicas G).toMeasure) →
      Tendsto (fun d => ∫ G, z d G ∂(P d).toMeasure) atTop
        (𝓝 (∫ R, g R ∂Λ.toMeasure))

def vsMeanLimitStatement : Prop :=
  ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
    (k : ℕ) (A : ∀ d, Fin k → Window (S d)) (ν : OrderLaw) (Λ : Law Arr),
    FourMoments ν Λ → jointConvergence P A Λ → ∀ (f : C(Signed, ℝ)) (i : Fin k),
      Tendsto (fun d => ∫ G, ∫ x, f x ∂(conditional (A d i) G).toMeasure ∂(P d).toMeasure)
        atTop (𝓝 (∫ x, f x ∂(onSigned ν).toMeasure))

def vsSquareLimitStatement : Prop :=
  ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
    (k : ℕ) (A : ∀ d, Fin k → Window (S d)) (ν : OrderLaw) (Λ : Law Arr),
    FourMoments ν Λ → jointConvergence P A Λ → ∀ (f : C(Signed, ℝ)) (i : Fin k),
      let u := ∫ x, f x ∂(onSigned ν).toMeasure
      let w := ∫ x, f x ^ 2 ∂(onSigned ν).toMeasure
      Tendsto (fun d => ∫ G, (∫ x, f x ∂(conditional (A d i) G).toMeasure) ^ 2 ∂(P d).toMeasure)
        atTop (𝓝 ((w + 2 * u ^ 2) / 3))

def vsThreeLimitsStatement : Prop :=
  ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
    (k : ℕ) (A : ∀ d, Fin k → Window (S d)) (ν : OrderLaw) (Λ : Law Arr),
    FourMoments ν Λ → jointConvergence P A Λ → ∀ (f : C(Signed, ℝ)) (i : Fin k),
      let u := ∫ x, f x ∂(onSigned ν).toMeasure
      let w := ∫ x, f x ^ 2 ∂(onSigned ν).toMeasure
      let m := fun d G => ∫ x, f x ∂(conditional (A d i) G).toMeasure
      Tendsto (fun d => ∫ G, m d G ∂(P d).toMeasure) atTop (𝓝 u) ∧
      Tendsto (fun d => ∫ G, ∫ x, f x ^ 2 ∂(conditional (A d i) G).toMeasure ∂(P d).toMeasure)
        atTop (𝓝 w) ∧
      Tendsto (fun d => ∫ G, m d G ^ 2 ∂(P d).toMeasure) atTop (𝓝 ((w + 2 * u ^ 2) / 3))

def vsScalarSplitStatement : Prop :=
  ∀ (a b c : Dim → ℝ) (u w : ℝ),
    Tendsto a atTop (𝓝 u) → Tendsto b atTop (𝓝 w) →
    Tendsto c atTop (𝓝 ((w + 2 * u ^ 2) / 3)) →
    Tendsto (fun d => b d - a d ^ 2) atTop (𝓝 (w - u ^ 2)) ∧
    Tendsto (fun d => c d - a d ^ 2) atTop (𝓝 ((w - u ^ 2) / 3)) ∧
    Tendsto (fun d => b d - c d) atTop (𝓝 (2 * (w - u ^ 2) / 3))

end Parisi
