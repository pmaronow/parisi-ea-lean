module
public import Parisi.Sensitivity.Statements.Energy

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Parisi
open Local Contracts

def SensIdentityStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V),
    1 - oddField p K id / p.γ = mean (fun i => sensQ (amplitudes p K) (Sum.inl i))

def SensIdentityStepStatement : Prop :=
  SensExpandFieldStatement → SensIBPStatement → SensIdentityStatement

def SensReplicaSiteStatement : Prop :=
  ReplicasStatement →
  ∀ (V : Type) [Fintype V] (G : Law (Spin V)) (i : V),
    Integrable (fun σ => u σ 0 1 i) (replicas G).toMeasure ∧
    (∫ σ, u σ 0 1 i ∂(replicas G).toMeasure) = sensLawSq (Sum.inl i) G

def SensReplicaSumStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : Ensemble V) (w : V → ℝ),
    average P (fun σ => weighted w σ 0 1) =
      ∑ j, w j * ∫ G, sensLawSq (Sum.inl j) G ∂P.toMeasure

def SensReplicaSumStepStatement : Prop :=
  SensReplicaSiteStatement → ReplicasStatement → SensLawSqStatement → SensSignsStatement →
    SensReplicaSumStatement

def SensRowSumStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    ValidProfile K →
    mean (fun i => average (profileEnsemble p K) (fun σ => weighted (K i) σ 0 1)) =
      mean (fun i => row K i * sensQ (amplitudes p K) (Sum.inl i))

def SensRowSumStepStatement : Prop :=
  SensReplicaSumStatement → SensRealizedStatement → SensRowSumStatement

def SensDeviationStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (K : Profile V) (q : V → ℝ),
    (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
    |mean q - mean (fun i => row K i * q i)| ≤ Real.sqrt (defect K)

end Parisi
