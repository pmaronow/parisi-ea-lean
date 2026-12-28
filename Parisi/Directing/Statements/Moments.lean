module
public import Parisi.Directing.Statements.Fixed

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Contracts

def DirEvalStatement : Prop :=
  ∀ [BorelSpace (Law Signed)] (Z : Type) [MeasurableSpace Z]
      (n : ℕ) (f : Fin n → C(Signed, ℝ)) (u : Fin n → Z → Law Signed),
    (∀ j, Measurable (u j)) →
    Measurable (fun z => ∏ j, ∫ x, f j x ∂(u j z).toMeasure) ∧
    ∀ (μ : Measure Z) [IsFiniteMeasure μ],
      Integrable (fun z => ∏ j, ∫ x, f j x ∂(u j z).toMeasure) μ

def DirProjectStatement : Prop :=
  ∀ [BorelSpace (Law Signed)] (Q Q' : Law (Law Signed)),
    WeakTests (fun _ => diagLaw 1 Q) (diagLaw 1 Q') → WeakTests (fun _ => Q) Q'

def DirNestedStatement : Prop :=
  WeakLawsStatement → BorelSpace (Law Signed) ∧
    ∀ [BorelSpace (Law Signed)], BorelSpace (Law (Law Signed)) ∧
      ∀ (Q Q' : Law (Law Signed)), WeakTests (fun _ => Q) Q' → Q = Q'

def DirDiagStatement : Prop :=
  ∀ [BorelSpace (Law Signed)] (Q : Law (Law Signed))
      (n : ℕ) (j : Fin n → Fin 1) (f : Fin n → C(Signed, ℝ)),
    (∫ M, evalProduct j f M ∂(diagLaw 1 Q).toMeasure) =
      ∫ q, dirMoment f q ∂Q.toMeasure

def DirTestMomentsStatement : Prop :=
  ∀ [BorelSpace (Law Signed)] (P : Law Arr) (Q Q' : Law (Law Signed)),
    PairMoments P Q → PairMoments P Q' →
      TestMoments (fun _ => diagLaw 1 Q) (diagLaw 1 Q')

def DirUniqueStatement : Prop :=
  WeakLawsStatement →
  ∀ (P : Law Arr) (Q Q' : Law (Law Signed)), PairMoments P Q → PairMoments P Q' → Q = Q'

end Parisi
