module
public import Parisi.RetentionIdentity.Statements.Sampling
public import Parisi.RetentionIdentity.Statements.Transport

@[expose] public section
noncomputable section
namespace Parisi
open Local

def riSlope {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (s : Finset V) : ℝ :=
  ∑ i, riOmit a i s * (if i ∈ s then 1 else -1)

def riMassDerivStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : ℝ) (s : Finset V),
    HasDerivAt (fun x => bernoulliMass x s) (riSlope a s) a

def riProductRuleStatement : Prop :=
  riMassProductStatement → riMassDerivStatement

def riSignedPairStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : ℝ), 0 < a →
    ∀ (i : V) (f : Finset V → ℝ),
    (∑ s, riOmit a i s * (if i ∈ s then 1 else -1) * f s) =
      ∑ s, riMark a i s * (f s - f (s.erase i))

def riSignedPairStepStatement : Prop :=
  riPairSplitStatement → riFactorsStatement → riSignedPairStatement

def riWeightSumStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (a : ℝ), 0 < a →
    ∀ f : Finset V → ℝ, (∑ s, riSlope a s * f s) / Fintype.card V =
      distinguished a (fun s => mean (fun i : s => f s - f (s.erase i.val)))

def riWeightSumStepStatement : Prop :=
  riSignedPairStatement → riBiasStatement → riWeightSumStatement

def riDeletionStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    ValidProfile K → ∀ a : ℝ, 0 < a → ∀ (s : Finset V), s.Nonempty →
    mean (fun i : s => riD p (retained K a s) - riD p (retained K a (s.erase i.val))) =
      atField p (barI p (retained K a s))

def riWeightContributionStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V), ValidProfile K → ∀ a : ℝ, 0 < a →
    (∑ s, riSlope a s * riD p (retained K a s)) / Fintype.card V =
      distinguished a (fun s => atField p (barI p (retained K a s)))

def riAdditionStatement : Prop :=
  riMassDerivStatement ∧ riWeightContributionStatement

end Parisi
