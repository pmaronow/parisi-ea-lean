module
public import Parisi.WeightedInterpolation.Statements.Product
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
open MeasureTheory Set Topology
namespace Parisi.WeightedInterpolation

variable {I : Type} [Fintype I] {m : ℕ}

def scale (u : ℝ) : ℝ := 1 / (2 * Real.sqrt u)

def path (w : I → ℝ) (U V : Factor I m) (u : ℝ) :=
  sample w U V (Real.sqrt u) (Real.sqrt (1-u))

def velocity (w : I → ℝ) (U V : Factor I m) (u : ℝ) (z : Inputs m) : ℝ :=
  scale u * leftAvg w U V (Real.sqrt u) (Real.sqrt (1-u)) z -
  scale (1-u) * rightAvg w U V (Real.sqrt u) (Real.sqrt (1-u)) z

def expectation (w : I → ℝ) (U V : Factor I m) (u : ℝ) : ℝ :=
  ∫ z, path w U V u z ∂joint m

def ArcCalculusStatement : Prop :=
  ∀ (S : Type) [Fintype S] (X Y : S → ℝ) (u : ℝ), u ∈ Ioo (0 : ℝ) 1 →
    let v := fun i => scale u * X i - scale (1-u) * Y i
    (∀ i, HasDerivAt (fun a => Real.sqrt a * X i + Real.sqrt (1-a) * Y i) (v i) u) ∧
    ∀ r : S → ℝ, avg r v = scale u * avg r X - scale (1-u) * avg r Y

def SpeedBoundStatement : Prop :=
  ∀ u ∈ Ioo (0 : ℝ) 1, ∃ (K : ℝ) (J : Set ℝ), J ∈ 𝓝 u ∧ J ⊆ Ioo (0 : ℝ) 1 ∧
    ∀ a ∈ J, ∀ X Y L : ℝ, |X| ≤ L → |Y| ≤ L →
      |scale a * X - scale (1-a) * Y| ≤ K * L

def SampleDerivativeStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w →
    ∀ (n : ℕ) (U V : Factor S n) (z : Inputs n) (u : ℝ), u ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun a => path w U V a z) (velocity w U V u z) u

def ArcContinuityStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w →
    ∀ (n : ℕ) (U V : Factor S n), ContinuousOn (expectation w U V) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, Integrable (path w U V u) (joint n)

def ArcDerivativeStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w →
    ∀ (n : ℕ) (U V : Factor S n) (u : ℝ), u ∈ Ioo (0 : ℝ) 1 →
      Integrable (velocity w U V u) (joint n) ∧
      HasDerivAt (expectation w U V) (∫ z, velocity w U V u z ∂joint n) u

end Parisi.WeightedInterpolation
