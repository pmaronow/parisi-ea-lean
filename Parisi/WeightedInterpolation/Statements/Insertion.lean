module
public import Parisi.WeightedInterpolation.Statements.Finite

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi.WeightedInterpolation

abbrev Draw (n : ℕ) := Fin (n+1) → ℝ
abbrev Factor (S : Type) (n : ℕ) := S → Draw n
abbrev normal (n : ℕ) : Measure (Draw n) := (iid (Fin (n+1))).toMeasure

variable {S : Type} {n : ℕ}

def field (U : Factor S n) (g : Draw n) : S → ℝ := fun i => Local.lin (U i) g

def gram (U : Factor S n) : Matrix S S ℝ := Matrix.of fun i j => Local.lin (U i) (U j)

def tilt [Fintype S] (w b : S → ℝ) (U : Factor S n) (s : ℝ) (g : Draw n) : S → ℝ :=
  mass w (fun i => b i + s * field U g i)

def ProductLawStatement : Prop :=
  ∀ n : ℕ, normal n = Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1)

def RawRowStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w →
    ∀ (b : S → ℝ) (n : ℕ) (U : Factor S n) (s : ℝ) (i : S),
      Integrable (fun g => tilt w b U s g i * field U g i) (normal n)

def CostRowStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w →
    ∀ (b : S → ℝ) (n : ℕ) (U : Factor S n) (s : ℝ), 0 < s → ∀ i : S,
      Integrable (fun g => row (tilt w b U s g) (gram U) i) (normal n)

def InsertRowStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w →
    ∀ (b : S → ℝ) (n : ℕ) (U : Factor S n) (s : ℝ), 0 < s → ∀ i : S,
      Integrable (fun g => tilt w b U s g i * field U g i) (normal n) →
      Integrable (fun g => row (tilt w b U s g) (gram U) i) (normal n) →
      (∫ g, tilt w b U s g i * field U g i ∂normal n) =
        s * ∫ g, row (tilt w b U s g) (gram U) i ∂normal n

def InsertionStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w →
    ∀ (b : S → ℝ) (n : ℕ) (U : Factor S n) (s : ℝ), 0 < s →
      Integrable (fun g => avg (tilt w b U s g) (field U g)) (normal n) ∧
      Integrable (fun g => cost (tilt w b U s g) (gram U)) (normal n) ∧
      (∫ g, avg (tilt w b U s g) (field U g) ∂normal n) =
        s * ∫ g, cost (tilt w b U s g) (gram U) ∂normal n

end Parisi.WeightedInterpolation
