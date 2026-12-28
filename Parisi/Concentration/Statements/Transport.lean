module
public import Parisi.Concentration.Statements.Milestones
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

def ConcPullStatement : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℕ) (e : I ≃ Fin n),
    Measurable (concChange e) → Measurable (concChange e.symm) →
    ∀ (P : Law (I → ℝ)) (f : (I → ℝ) → ℝ), Measurable f → Integrable f P.toMeasure →
      let Q := P.map (concChange e)
      let g := f ∘ concChange e.symm
      Integrable g Q.toMeasure ∧
      ∀ t : ℝ, P.toMeasure.real {x | t ≤ |concCenter P f x|} =
        Q.toMeasure.real {z | t ≤ |concCenter Q g z|}

def ConcIntegrableStatement : Prop :=
  BrascampStatement →
    ∀ (I : Type) [Fintype I] (P : Law (I → ℝ)), strongLaw 1 P →
      ∀ (f : (I → ℝ) → ℝ) (L : ℝ), 0 < L → lip L f → Integrable f P.toMeasure

def ConcEmptyStatement : Prop :=
  ∀ (I : Type) [Fintype I] [IsEmpty I] (P : Law (I → ℝ)) (f : (I → ℝ) → ℝ) (L : ℝ),
    Integrable f P.toMeasure ∧ concTails P f L

def ConcTransportStatement : Prop :=
  ∀ (I : Type) [Fintype I] (P : Law (I → ℝ)), strongLaw 1 P →
    ∀ (f : (I → ℝ) → ℝ) (L : ℝ), 0 < L → lip L f →
      Integrable f P.toMeasure → concTails P f L

end Parisi
