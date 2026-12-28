module
public import Parisi.WeightedInterpolation.Statements.Insertion
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi.WeightedInterpolation

abbrev Inputs (n : ℕ) := Draw n × Draw n
abbrev joint (n : ℕ) : Measure (Inputs n) := (normal n).prod (normal n)

variable {S : Type} {n : ℕ}

def mix (U V : Factor S n) (s t : ℝ) (z : Inputs n) (i : S) : ℝ :=
  s * field U z.1 i + t * field V z.2 i

variable [Fintype S]

def budget (U V : Factor S n) (z : Inputs n) : ℝ :=
  (∑ i, |field U z.1 i|) + ∑ i, |field V z.2 i|

def sample (w : S → ℝ) (U V : Factor S n) (s t : ℝ) (z : Inputs n) : ℝ :=
  logZ w (mix U V s t z)

def leftAvg (w : S → ℝ) (U V : Factor S n) (s t : ℝ) (z : Inputs n) : ℝ :=
  avg (mass w (mix U V s t z)) (field U z.1)

def rightAvg (w : S → ℝ) (U V : Factor S n) (s t : ℝ) (z : Inputs n) : ℝ :=
  avg (mass w (mix U V s t z)) (field V z.2)

def contracted (w : S → ℝ) (U V : Factor S n) (s t : ℝ)
    (M : Matrix S S ℝ) (z : Inputs n) : ℝ := cost (mass w (mix U V s t z)) M

def FieldIntegralStatement : Prop :=
  ∀ (I : Type) (m : ℕ) (U : Factor I m) (i : I),
    Integrable (fun g => field U g i) (normal m)

def BudgetIntegralStatement : Prop :=
  ∀ (I : Type) [Fintype I] (m : ℕ) (U V : Factor I m), Integrable (budget U V) (joint m)

def SampleBoundStatement : Prop :=
  ∀ (I : Type) [Fintype I] (w : I → ℝ), Weights w →
    ∀ (m : ℕ) (U V : Factor I m) (s t : ℝ) (z : Inputs m),
      |leftAvg w U V s t z| ≤ budget U V z ∧ |rightAvg w U V s t z| ≤ budget U V z ∧
      (|s| ≤ 1 → |t| ≤ 1 → |sample w U V s t z| ≤ |logZ w 0| + budget U V z)

def SampleContinuousStatement : Prop :=
  ∀ (I : Type) [Fintype I] (w : I → ℝ), Weights w →
    ∀ (m : ℕ) (U V : Factor I m) (s t : ℝ),
      Continuous (sample w U V s t) ∧ Continuous (leftAvg w U V s t) ∧
      Continuous (rightAvg w U V s t) ∧ (∀ M, Continuous (contracted w U V s t M)) ∧
      ∀ z : Inputs m, Continuous (fun u : ℝ =>
        sample w U V (Real.sqrt u) (Real.sqrt (1-u)) z)

def ProductIntegralStatement : Prop :=
  ∀ (I : Type) [Fintype I] (w : I → ℝ), Weights w →
    ∀ (m : ℕ) (U V : Factor I m) (s t : ℝ),
      Integrable (leftAvg w U V s t) (joint m) ∧
      Integrable (rightAvg w U V s t) (joint m) ∧
      ∀ M, Integrable (contracted w U V s t M) (joint m)

def ProductInsertionStatement : Prop :=
  ∀ (I : Type) [Fintype I] (w : I → ℝ), Weights w →
    ∀ (m : ℕ) (U V : Factor I m) (s t : ℝ), 0 < s → 0 < t →
      (∫ z, leftAvg w U V s t z ∂joint m) =
        s * (∫ z, contracted w U V s t (gram U) z ∂joint m) ∧
      (∫ z, rightAvg w U V s t z ∂joint m) =
        t * (∫ z, contracted w U V s t (gram V) z ∂joint m)

end Parisi.WeightedInterpolation
