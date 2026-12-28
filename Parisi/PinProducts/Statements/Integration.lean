module
public import Parisi.PinProducts.Statements.Orders
public import Parisi.PinProducts.Statements.Observables

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial

namespace PP
def Eval {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (a : ℝ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = a

variable {d : Dim} {L : Side} {j : ℕ}

def Transform (p : Parameters) (d : Dim) {I : Type} [Fintype I] (w : I → Tag) : Prop :=
  ∀ a : I → ℝ, Eval (iid I).toMeasure (fun z => weight p d w z * tilt p d a z)
    (∏ c, response p d (w c) (a c))

def changed (p : Parameters) (i : System) (B last : Finset (Torus d L))
    (w : Features (Torus d L) → Tag) (D : Fin j → Finset (Torus d L)) (e : Env d L) : ℝ :=
  likelihood p B e.1 * weight p d w e.1 * blockTerm p i B last D e

def piece (p : Parameters) (i : System) (B last : Finset (Torus d L))
    (w : Features (Torus d L) → Tag) (D : Fin j → Finset (Torus d L))
    (σ : Fin j → Spin (Torus d L)) (e : Env d L) : ℝ :=
  likelihood p B e.1 * (weight p d w e.1 * tilt p d (slope B D σ) e.1) *
    tupleMass last σ (G p i B e)

def answers (p : Parameters) (B : Finset (Torus d L)) (w : Features (Torus d L) → Tag)
    (D : Fin j → Finset (Torus d L)) (σ : Fin j → Spin (Torus d L)) : ℝ :=
  ∏ c, response p d (w c) (slope B D σ c)

def value (p : Parameters) (i : System) (B last : Finset (Torus d L))
    (w : Features (Torus d L) → Tag) (D : Fin j → Finset (Torus d L)) : ℝ :=
  ∑ σ, answers p B w D σ * ∫ e, tupleMass last σ (G p i B e) ∂ambient d L

end PP

def PPFiniteSumStatement : Prop :=
  ∀ (X I : Type) [MeasurableSpace X] (μ : Measure X) (s : Finset I)
    (f : I → X → ℝ) (a : I → ℝ) (F : X → ℝ),
    (∀ x, F x = ∑ l ∈ s, f l x) → (∀ l ∈ s, PP.Eval μ (f l) (a l)) →
      PP.Eval μ F (∑ l ∈ s, a l)

def PPIncidentStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (w : Features (Torus d L) → PP.Tag),
    Measurable (PP.weight p d w) → (∀ c, c ∉ incident B → w c = .idle) →
    incidentWeight B (PP.weight p d w) ∧ ∀ (j : ℕ) (D : Fin j → Finset (Torus d L))
      (σ : Fin j → Spin (Torus d L)),
      incidentWeight B (fun z => PP.weight p d w z * PP.tilt p d (PP.slope B D σ) z)

def PPTiltSumStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (j : ℕ)
    (D : Fin j → Finset (Torus d L)) (σ : Fin j → Spin (Torus d L)) (z : Noise (Torus d L)),
    (∏ l, PP.tilt p d (PP.delta B (D l) (σ l)) z) = PP.tilt p d (PP.slope B D σ) z

def PPTupleExpansionStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B last : Finset (Torus d L))
    (w : Features (Torus d L) → PP.Tag) (j : ℕ) (D : Fin j → Finset (Torus d L))
    (e : Env d L),
    (∀ l, numerator p i B (fun _ => 1) e (D l) =
      ∑ σ, PP.mass (PP.G p i B e) σ * PP.tilt p d (PP.delta B (D l) σ) e.1) →
    (∀ σ : Fin j → Spin (Torus d L), (∏ l, PP.tilt p d (PP.delta B (D l) (σ l)) e.1) =
      PP.tilt p d (PP.slope B D σ) e.1) →
    PP.changed p i B last w D e = ∑ σ, PP.piece p i B last w D σ e

def PPPieceStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B last : Finset (Torus d L))
    (w : Features (Torus d L) → PP.Tag) (j : ℕ) (D : Fin j → Finset (Torus d L))
    (σ : Fin j → Spin (Torus d L)), likelihoodFacts p B → Measurable (PP.G p i B) →
    PP.Transform p d w →
    incidentWeight B (fun z => PP.weight p d w z * PP.tilt p d (PP.slope B D σ) z) →
    PP.Eval (ambient d L) (PP.piece p i B last w D σ)
      (PP.answers p B w D σ * ∫ e, PP.tupleMass last σ (PP.G p i B e) ∂ambient d L)

def PPBlockEvalStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B last : Finset (Torus d L))
    (w : Features (Torus d L) → PP.Tag) (j : ℕ) (D : Fin j → Finset (Torus d L)),
    likelihoodFacts p B → Measurable (PP.weight p d w) → (∀ c, c ∉ incident B → w c = .idle) →
    PP.Transform p d w → (∀ l, D l ⊆ B) →
      PP.Eval (ambient d L) (PP.changed p i B last w D) (PP.value p i B last w D)

def PPMarkedSumStatement : Prop :=
  ∀ (X I : Type) [MeasurableSpace X] [Fintype I] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : I → X → ℝ) (a : I → ℝ) (R : ℝ) (F : X → ℝ),
    (∀ l, Measurable (f l) ∧ ∀ x, |f l x| ≤ 1) →
    (∀ x, (∑ l, a l * f l x) = F x) →
    Integrable F μ ∧ (∑ l, R * a l * ∫ x, f l x ∂μ) = R * ∫ x, F x ∂μ

def PPGoodValueStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B last : Finset (Torus d L))
    (w : Features (Torus d L) → PP.Tag) (k : ℕ) (S T : Fin k → Finset (Torus d L)) (R : ℝ),
    likelihoodFacts p B →
    (∀ σ, PP.answers p B w S σ = R * ∏ l, character (T l) (σ l)) →
    PP.value p i B last w S = R * samples p i B B (fun _ => PP.chars T last)

end Parisi
