module
public import Parisi.Quenched.Statements.Replica
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi

def QuenchedTupleSpaceStatement : Prop :=
  Contracts.WeakLawsStatement →
  ∀ k : ℕ, BorelSpace (Fin k → Law Signed) ∧ CompactSpace (Fin k → Law Signed)

def QuenchedArrayTestStatement : Prop :=
  ∀ (k n : ℕ) (j : Fin n → Fin k) (f : Fin n → C(Signed, ℝ)),
    Continuous (quenchedArrayTest j f)

def QuenchedEvalTestStatement : Prop :=
  ∀ (k n : ℕ) (j : Fin n → Fin k) (f : Fin n → C(Signed, ℝ)),
    (∀ (m : Fin n) (ν : Law Signed), Integrable (f m) ν.toMeasure) ∧
    Continuous (evalProduct j f)

def QuenchedPushStatement : Prop :=
  Contracts.ReplicasStatement → Contracts.WeakLawsStatement →
  ∀ (V : Type) [Countable V] (P : Ensemble V) (k : ℕ) (A : Fin k → Window V)
    (g : (Fin k → Law Signed) → ℝ), Continuous g →
    let c := fun (G : Law (Spin V)) i => conditional (A i) G
    Measurable c ∧ Integrable g (conditionalJoint A P).toMeasure ∧
    Integrable (fun G => g (c G)) P.toMeasure ∧
    (∫ M, g M ∂(conditionalJoint A P).toMeasure) = ∫ G, g (c G) ∂P.toMeasure

def QuenchedDiagMapStatement : Prop :=
  Contracts.WeakLawsStatement →
  ∀ (k : ℕ) (Q : Law (Law Signed)) (g : (Fin k → Law Signed) → ℝ), Continuous g →
    Integrable g (diagLaw k Q).toMeasure ∧
    Integrable (fun ν => g (fun _ => ν)) Q.toMeasure ∧
    (∫ M, g M ∂(diagLaw k Q).toMeasure) = ∫ ν, g (fun _ => ν) ∂Q.toMeasure

def QuenchedObservedStatement : Prop :=
  Contracts.ReplicasStatement → Contracts.WeakLawsStatement →
  ∀ (V : Type) [Countable V] (P : Ensemble V) (k n : ℕ) (A : Fin k → Window V)
    (j : Fin n → Fin k) (f : Fin n → C(Signed, ℝ)),
    let F := fun σ => quenchedArrayTest j f (fun i => window (A i) σ)
    (∀ G : Law (Spin V), Integrable F (replicas G).toMeasure) ∧
    Integrable (fun G => ∫ σ, F σ ∂(replicas G).toMeasure) P.toMeasure ∧
    Integrable (evalProduct j f) (conditionalJoint A P).toMeasure ∧
    average P F = ∫ M, evalProduct j f M ∂(conditionalJoint A P).toMeasure

def QuenchedDiagonalStatement : Prop :=
  Contracts.WeakLawsStatement →
  ∀ (k n : ℕ) (j : Fin n → Fin k) (f : Fin n → C(Signed, ℝ))
    (Λ : Law Arr) (Q : Law (Law Signed)), PairMoments Λ Q →
    Integrable (quenchedArrayTest j f) (diagLaw k Λ).toMeasure ∧
    Integrable (evalProduct j f) (diagLaw k Q).toMeasure ∧
    Integrable (fun R => quenchedArrayTest j f (fun _ => R)) Λ.toMeasure ∧
    Integrable (fun ν => evalProduct j f (fun _ => ν)) Q.toMeasure ∧
    (∫ R, quenchedArrayTest j f R ∂(diagLaw k Λ).toMeasure) =
      ∫ M, evalProduct j f M ∂(diagLaw k Q).toMeasure

def QuenchedMomentsStatement : Prop :=
  Contracts.ReplicasStatement → Contracts.WeakLawsStatement →
  ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
    (k : ℕ) (A : ∀ d, Fin k → Window (S d)) (Λ : Law Arr) (Q : Law (Law Signed)),
    PairMoments Λ Q → jointConvergence P A Λ →
      TestMoments (fun d => conditionalJoint (A d) (P d)) (diagLaw k Q)

def QuenchedWeakStatement : Prop :=
  Contracts.ReplicasStatement → Contracts.WeakLawsStatement →
  ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
    (k : ℕ) (A : ∀ d, Fin k → Window (S d)) (Q : Law (Law Signed)),
    TestMoments (fun d => conditionalJoint (A d) (P d)) (diagLaw k Q) →
      (∀ g : C(Fin k → Law Signed, ℝ),
        Integrable g (diagLaw k Q).toMeasure ∧
        ∀ d, Integrable (fun G => g (fun i => conditional (A d i) G)) (P d).toMeasure) ∧
      Main.Quenched P A Q

end Parisi
