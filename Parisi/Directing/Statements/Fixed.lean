module
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory
open Parisi.Contracts
namespace Parisi

variable {X : Type} {n : ℕ}

def dirPairLaw [MeasurableSpace X] (a : X × X → Signed) (G : Law X) : Law Signed :=
  (replicas G).map fun v => a (v 0, v 1)

def dirSlot (a : X × X → Signed) (j : ℕ) (g : C(Signed, ℝ)) (v : ℕ → X) : ℝ :=
  g (a (v (2 * j), v (2 * j + 1)))

def dirStream (a : X × X → Signed) (f : Fin n → C(Signed, ℝ)) (v : ℕ → X) : ℝ :=
  ∏ j, dirSlot a j.val (f j) v

def dirMoment (f : Fin n → C(Signed, ℝ)) (q : Law Signed) : ℝ :=
  ∏ j, ∫ x, f j x ∂q.toMeasure

def DirPullProductStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (n : ℕ) (f : Fin n → C(Signed, ℝ))
      (u : Fin n → Z → Signed), (∀ j, Measurable (u j)) →
    Measurable (fun z => ∏ j, f j (u j z)) ∧
    ∀ (μ : Measure Z) [IsFiniteMeasure μ], Integrable (fun z => ∏ j, f j (u j z)) μ

def DirSlotLawStatement : Prop :=
  ReplicasStatement →
  ∀ (X : Type) [MeasurableSpace X] (a : X × X → Signed), Measurable a →
    ∀ (G : Law X) (j : ℕ) (g : C(Signed, ℝ)),
      Integrable (dirSlot a j g) (replicas G).toMeasure ∧
      (∫ v, dirSlot a j g v ∂(replicas G).toMeasure) =
        ∫ x, g x ∂(dirPairLaw a G).toMeasure

def DirSplitStatement : Prop :=
  ReplicasStatement →
  ∀ (X : Type) [MeasurableSpace X] (a : X × X → Signed) (G : Law X)
      (n : ℕ) (f : Fin n → C(Signed, ℝ)) (g : C(Signed, ℝ)),
    Integrable (dirStream a f) (replicas G).toMeasure →
    Integrable (dirSlot a n g) (replicas G).toMeasure →
    (∫ v, dirStream a f v * dirSlot a n g v ∂(replicas G).toMeasure) =
      (∫ v, dirStream a f v ∂(replicas G).toMeasure) *
        ∫ v, dirSlot a n g v ∂(replicas G).toMeasure

def DirStreamIntegrableStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (a : X × X → Signed), Measurable a →
    ∀ (G : Law X) (n : ℕ) (f : Fin n → C(Signed, ℝ)),
      Integrable (dirStream a f) (replicas G).toMeasure

def DirFixedStatement : Prop :=
  ReplicasStatement →
  ∀ (X : Type) [MeasurableSpace X] (a : X × X → Signed), Measurable a →
    ∀ (G : Law X) (n : ℕ) (f : Fin n → C(Signed, ℝ)),
      (∫ v, dirStream a f v ∂(replicas G).toMeasure) = dirMoment f (dirPairLaw a G)

end Parisi
