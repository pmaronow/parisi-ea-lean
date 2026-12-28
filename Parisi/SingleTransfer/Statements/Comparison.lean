module
public import Parisi.SingleTransfer.Statements.Orbit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Parisi
open Spatial Local Parisi.ST Contracts

namespace ST
variable {d : Dim} {L : Side}
def angle (d : Dim) : ℝ := Real.rpow (kappa d) (1 / 4 : ℝ)
def cost (p : Parameters) : ℝ := 1 + 2 * Real.sqrt (max p.t p.γ)

def stClip (f : Obs d L) (n : ℕ) : Obs d L :=
  fun w σ => max (-(n : ℝ)) (min (n : ℝ) (f w σ))

def SmoothAt (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (Z : Finset (Col d L)) (f : Obs d L) (b : W d L → ℝ), Active p Z → Uses Z f →
    Regular f b → |avg p 1 f - avg p 0 f| ≤
      Real.sqrt (kappa d) * Real.sqrt Z.card * Real.sqrt (∫ w, b w ∂μ d L)

def BoundedAt (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (Z : Finset (Col d L)) (f : Obs d L), Active p Z → Uses Z f →
    Measurable (Function.uncurry f) → Bdd f →
    |avg p 1 f - avg p 0 f| ≤ cost p * angle d * Real.sqrt Z.card * rmsF f

def MeasurableAt (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (Z : Finset (Col d L)) (f : Obs d L), Active p Z → Uses Z f →
    Measurable (Function.uncurry f) → Integrable (fun w => mx f w ^ 2) (μ d L) →
    |avg p 1 f - avg p 0 f| ≤ cost p * angle d * Real.sqrt Z.card * rmsF f

end ST

def StCancelStatement : Prop :=
  ∀ (N k r A x y : ℝ), 0 < N → 0 ≤ k → 0 ≤ r → 0 ≤ A →
    |N * x - N * y| ≤ Real.sqrt (N * r * A) * Real.sqrt (N * k) →
    |x - y| ≤ Real.sqrt k * Real.sqrt r * Real.sqrt A

def StSmoothStatement : Prop :=
  BrascampStatement → GaugeStatement → GeometryStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L → pathFacts p d L →
      SmoothAt p d L

def StChoiceStatement : Prop :=
  ∀ d : Dim, angle d ∈ Ioc (0 : ℝ) 1 ∧ Real.sqrt (kappa d) = angle d * angle d

def StTriangleStatement : Prop :=
  ∀ (θ K r M A x y u v : ℝ), 0 < θ → 0 ≤ r → A ≤ θ⁻¹ * M →
    |u - v| ≤ θ * θ * r * A → |u - x| ≤ K * θ * r * M →
    |v - y| ≤ K * θ * r * M → |x - y| ≤ (1 + 2 * K) * θ * r * M

def StBoundedStatement : Prop :=
  GaussianStatement → ∀ (p : Parameters) (d : Dim) (L : Side),
    auxFacts p d L → SmoothAt p d L → BoundedAt p d L

def StClipStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (f : Obs d L), Uses Z f →
    Measurable (Function.uncurry f) → Integrable (fun w => mx f w ^ 2) (μ d L) →
    ∀ n, Uses Z (stClip f n) ∧ Measurable (Function.uncurry (stClip f n)) ∧
      Bdd (stClip f n) ∧ rmsF (stClip f n) ≤ rmsF f

def StMaxIntegrableStatement : Prop :=
  ∀ {d : Dim} {L : Side} (f : Obs d L), Measurable (Function.uncurry f) →
    Integrable (fun w => mx f w ^ 2) (μ d L) →
    Measurable (mx f) ∧ Integrable (fun e : Env d L => mx f e.1) (ambient d L)

def StClipLimitStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (s : ℝ) (f : Obs d L),
    weightMeas p d L s → (∀ e : Env d L, (∀ σ, 0 < wt p s e σ) ∧ ∑ σ, wt p s e σ = 1) →
    Measurable (Function.uncurry f) → Integrable (fun e : Env d L => mx f e.1) (ambient d L) →
    Integrable (fun e => ∑ σ, wt p s e σ * f e.1 σ) (ambient d L) ∧
      Tendsto (fun n => avg p s (stClip f n)) atTop (𝓝 (avg p s f))

def StUnclipStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    BoundedAt p d L → MeasurableAt p d L

def StFixedStatement : Prop :=
  BrascampStatement → GaussianStatement → GaugeStatement → GeometryStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L → pathFacts p d L →
      singleTransfer p (cost p) d L

end Parisi
