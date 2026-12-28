module
public import Parisi.RetentionIdentity.Statements.Sampling

@[expose] public section
noncomputable section
open Set
namespace Parisi
open Local

def riLinear {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (s : Finset V) (x : V → ℝ) : ℝ :=
  ∑ j, x j * riBit s j / a

def riLinearMeanStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : ℝ), 0 < a →
    ∀ (i : V) (x : V → ℝ), x i = 0 →
    (∑ s, riMark a i s * riLinear a s x) = ∑ j, x j

def riLinearMeanStepStatement : Prop :=
  riMarkFirstStatement → riLinearMeanStatement

def riCrossStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : ℝ), 0 < a →
    ∀ (i : V) (x : V → ℝ), x i = 0 → ∀ j k,
    (∑ s, riMark a i s * (x j * riBit s j / a) * (x k * riBit s k / a)) =
      x j * x k + if j = k then (1 - a) / a * x j ^ 2 else 0

def riCrossStepStatement : Prop :=
  riMarkSecondStatement → riCrossStatement

def riLinearSquareStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : ℝ), 0 < a →
    ∀ (i : V) (x : V → ℝ), x i = 0 →
    (∑ s, riMark a i s * riLinear a s x ^ 2) =
      (∑ j, x j)^2 + (1 - a) / a * ∑ j, x j ^ 2

def riSquareStepStatement : Prop :=
  riCrossStatement → riLinearSquareStatement

def riCenteredStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : ℝ), 0 < a →
    ∀ (i : V) (x : V → ℝ), x i = 0 →
    (∑ s, riMark a i s * (riLinear a s x - 1)^2) =
      ((∑ j, x j) - 1)^2 + (1 - a) / a * ∑ j, x j ^ 2

def riCenterStepStatement : Prop :=
  riMarkOneStatement → riLinearMeanStatement → riLinearSquareStatement → riCenteredStatement

def riEncodingStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (a : ℝ)
      (s : Finset V) (i : s),
    row (retained K a s) i = riLinear a s (K i.val) ∧
    rowSq (retained K a s) i = riLinear a s (fun j => K i.val j ^ 2 / a)

def riAverageStepStatement : Prop :=
  riBiasStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (a : ℝ), 0 < a →
    ∀ (f : (s : Finset V) → s → ℝ) (g : Finset V → V → ℝ) (b : V → ℝ),
    (∀ (s : Finset V) (i : s), f s i = g s i.val) →
    (∀ i, (∑ s, riMark a i s * g s i) = b i) →
    distinguished a (fun s => mean (f s)) = mean b

def riRowMeanStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V), ValidProfile K →
    ∀ a : ℝ, 0 < a →
      distinguished a (fun s => mean (row (retained K a s))) = mean (row K)

def riThinMeanStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V), ValidProfile K →
    ∀ a : ℝ, 0 < a →
      distinguished a (fun s => thin (retained K a s)) = thin K / a

def riDefectMeanStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V), ValidProfile K →
    ∀ a : ℝ, 0 < a →
      distinguished a (fun s => defect (retained K a s)) =
        defect K + (1 - a) / a * thin K

def riStatisticsStatement : Prop :=
  riNormalizeStatement ∧ riRowMeanStatement ∧ riThinMeanStatement ∧ riDefectMeanStatement

end Parisi
