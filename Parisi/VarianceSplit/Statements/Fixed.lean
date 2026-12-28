module
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Parisi.Contracts Parisi.Main

def vsPairFactorStatement : Prop :=
  ReplicasStatement →
  ∀ (V : Type) [Countable V] (G : Law (Spin V)) (F : C(Fin 2 → Spin V, ℝ)),
    (∫ σ, F (sampleAt σ (fun j : Fin 2 => j.val)) *
      F (sampleAt σ (fun j : Fin 2 => 2 + j.val)) ∂(replicas G).toMeasure) =
      (replicaEval G (fun j : Fin 2 => j.val) F) ^ 2

def vsEvaluationIntegrableStatement : Prop :=
  BorelSpace (Law Signed) →
  ∀ (X : Type) [MeasurableSpace X] (P : Law X) (Q : X → Law Signed), Measurable Q →
    ∀ f : C(Signed, ℝ),
      let m := fun z => ∫ x, f x ∂(Q z).toMeasure
      Measurable m ∧ Integrable m P.toMeasure ∧ Integrable (fun z => m z ^ 2) P.toMeasure

def vsFixedMeanStatement : Prop :=
  ∀ (V : Type) [Countable V] (A : Window V) (G : Law (Spin V)) (f : C(Signed, ℝ)),
    (∫ x, f x ∂(conditional A G).toMeasure) =
      ∫ σ, f (window A σ 0 1) ∂(replicas G).toMeasure

def vsFixedSquareStatement : Prop :=
  ∀ (V : Type) [Countable V] (A : Window V) (G : Law (Spin V)) (f : C(Signed, ℝ)),
    (∫ x, f x ∂(conditional A G).toMeasure) ^ 2 =
      ∫ σ, pairTest f .separate (window A σ) ∂(replicas G).toMeasure

def vsConditionalMomentsStatement : Prop :=
  ∀ (V : Type) [Countable V] (P : Ensemble V) (A : Window V) (f : C(Signed, ℝ)),
    let m := fun G => ∫ x, f x ∂(conditional A G).toMeasure
    let w := fun G => ∫ x, f x ^ 2 ∂(conditional A G).toMeasure
    Measurable m ∧ Measurable w ∧ Integrable m P.toMeasure ∧
      Integrable w P.toMeasure ∧ Integrable (fun G => m G ^ 2) P.toMeasure

end Parisi
