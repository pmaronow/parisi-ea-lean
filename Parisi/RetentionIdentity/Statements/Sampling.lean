module
public import Parisi.Local.Retention

@[expose] public section
noncomputable section
open Set
namespace Parisi
open Local

def riBit {V : Type} [DecidableEq V] (s : Finset V) (i : V) : ℝ :=
  if i ∈ s then 1 else 0

def riOmit {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (i : V) (s : Finset V) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, if j ∈ s then a else 1 - a

def riMark {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (i : V) (s : Finset V) : ℝ :=
  bernoulliMass a s * riBit s i / a

def riMassProductStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : ℝ) (s : Finset V),
    bernoulliMass a s = ∏ i : V, if i ∈ s then a else 1 - a

def riMassOneStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : ℝ),
    ∑ s : Finset V, bernoulliMass a s = 1

def riPairSplitStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (i : V) (f : Finset V → ℝ),
    ∑ s, f s = ∑ s : Finset V, if i ∈ s then f s + f (s.erase i) else 0

def riFactorsStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : ℝ) (i : V) (s : Finset V), i ∈ s →
    riOmit a i (s.erase i) = riOmit a i s ∧
    bernoulliMass a s = a * riOmit a i s ∧
    bernoulliMass a (s.erase i) = (1 - a) * riOmit a i s

def riFactorStepStatement : Prop :=
  riMassProductStatement → riFactorsStatement

def riIndependentStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : ℝ) (i : V) (f : Finset V → ℝ),
    (∀ s, i ∈ s → f (s.erase i) = f s) →
    (∑ s, bernoulliMass a s * riBit s i * f s) =
      a * ∑ s, bernoulliMass a s * f s

def riPairExpectationStatement : Prop :=
  riPairSplitStatement → riFactorsStatement → riIndependentStatement

def riMarkOneStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : ℝ), 0 < a →
    ∀ i : V, ∑ s, riMark a i s = 1

def riMarkFirstStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : ℝ), 0 < a →
    ∀ i j : V, j ≠ i → (∑ s, riMark a i s * riBit s j) = a

def riMarkSecondStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : ℝ), 0 < a →
    ∀ i j k : V, j ≠ i → k ≠ i →
      (∑ s, riMark a i s * riBit s j * riBit s k) = if j = k then a else a^2

def riMarkFirstStepStatement : Prop :=
  riIndependentStatement → riMarkOneStatement → riMarkFirstStatement

def riMarkSecondStepStatement : Prop :=
  riIndependentStatement → riMarkFirstStatement → riMarkSecondStatement

def riBiasStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (a : ℝ), 0 < a →
    ∀ f : Finset V → V → ℝ,
      distinguished a (fun s => mean (fun i : s => f s i.val)) =
        mean (fun i => ∑ s, riMark a i s * f s i)

def riNormalizeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (a : ℝ), 0 < a →
    distinguished a (fun _ : Finset V => 1) = 1

def riBiasOneStepStatement : Prop :=
  riBiasStatement → riMarkOneStatement → riNormalizeStatement

def riSamplingStatement : Prop :=
  riMassProductStatement ∧ riPairSplitStatement ∧ riFactorsStatement ∧
  riMarkOneStatement ∧ riMarkFirstStatement ∧ riMarkSecondStatement ∧
  riBiasStatement ∧ riNormalizeStatement

end Parisi
