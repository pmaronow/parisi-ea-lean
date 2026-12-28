module
public import Parisi.Model.Public

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi

def diracCoord {ι : Type} (q : UnitQ) (i j : ι) : C(ι → ι → Signed, ℝ) :=
  ⟨fun R => ((R i j).val - q.val) ^ 2, by
    have h : Continuous (fun R : ι → ι → Signed => R i j) := continuous_apply_apply i j
    exact (h.subtype_val.sub continuous_const).pow 2⟩

def diracAtWindow {k : ℕ} (l : Fin k) (f : C(Arr, ℝ)) : C(Fin k → Arr, ℝ) :=
  ⟨fun U => f (U l), f.continuous.comp (continuous_apply l)⟩

def DiracRelabelStatement : Prop :=
  ∀ Λ : Law Arr, (∀ e : Equiv.Perm ℕ, Λ.map (fun R i j => R (e i) (e j)) = Λ) →
    ∀ i j : ℕ, i ≠ j →
      Measurable (fun R : Arr => R i j) ∧
      (Λ.map (fun R => R i j)).toMeasure = (Λ.map (fun R => R 0 1)).toMeasure

def DiracMarginalStatement : Prop :=
  ∀ (ν : OrderLaw) (Λ : Law Arr), IsCascade ν Λ → ∀ i j : ℕ, i ≠ j →
    Measurable (fun R : Arr => R i j) ∧ Measurable embed ∧
    (Λ.map (fun R => R i j)).toMeasure = (onSigned ν).toMeasure

def DiracAtomStatement : Prop :=
  ∀ (q : UnitQ) (Λ : Law Arr) (i j : ℕ),
    Measurable (fun R : Arr => R i j) → Measurable embed →
    (Λ.map (fun R => R i j)).toMeasure = (onSigned (diracProba q)).toMeasure →
    ∀ f : C(Signed, ℝ), Integrable (fun R => f (R i j)) Λ.toMeasure ∧
      (∫ R, f (R i j) ∂Λ.toMeasure) = f (embed q)

def DiracEntryStatement : Prop :=
  ∀ (q : UnitQ) (Λ : Law Arr), IsCascade (diracProba q) Λ → ∀ i j : ℕ, i ≠ j →
    Integrable (diracCoord q i j) Λ.toMeasure ∧
      (∫ R, diracCoord q i j R ∂Λ.toMeasure) = 0

def DiracRepeatStatement : Prop :=
  ∀ (Λ : Law Arr) (k : ℕ) (l : Fin k) (f : C(Arr, ℝ)),
    Integrable f Λ.toMeasure →
    Measurable (fun (R : Arr) (_ : Fin k) => R) ∧
    Integrable (diracAtWindow l f) (diagLaw k Λ).toMeasure ∧
    (∫ U, diracAtWindow l f U ∂(diagLaw k Λ).toMeasure) = ∫ R, f R ∂Λ.toMeasure

def DiracTupleStatement : Prop :=
  ∀ (q : UnitQ) (Λ : Law Arr), IsCascade (diracProba q) Λ → ∀ i j : ℕ, i ≠ j →
    ∀ (k : ℕ) (l : Fin k),
      Measurable (fun (R : Arr) (_ : Fin k) => R) ∧
      Integrable (diracAtWindow l (diracCoord q i j)) (diagLaw k Λ).toMeasure ∧
      (∫ U, diracAtWindow l (diracCoord q i j) U ∂(diagLaw k Λ).toMeasure) = 0

end Parisi
