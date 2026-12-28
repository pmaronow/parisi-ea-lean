module
public import Parisi.Spatial.Model

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial

abbrev gcSlots := ↥(Finset.range 2)

def gcFactorStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Test d L), First 2 F →
    ∃ f : (gcSlots → Spin (Torus d L)) → ℝ,
      F = fun σ => f ((Finset.range 2).restrict σ)

def gcPiMeasStatement : Prop :=
  ∀ (d : Dim) (L : Side) (f : (gcSlots → Spin (Torus d L)) → ℝ),
    Measurable (fun G : Law (Spin (Torus d L)) =>
      ∫ τ, f τ ∂Measure.pi (fun _ : gcSlots => G.toMeasure))

def gcCylinderAt (d : Dim) (L : Side) : Prop :=
  ∀ (F : Test d L), First 2 F →
    Measurable F ∧ (∃ M : ℝ, ∀ σ, ‖F σ‖ ≤ M) ∧
    Measurable (fun G : Law (Spin (Torus d L)) => ∫ σ, F σ ∂(replicas G).toMeasure)

def gcCylinderStatement : Prop := ∀ (d : Dim) (L : Side), gcCylinderAt d L

variable {d : Dim} {L : Side}

def gcLaw (p : Parameters) (i : System) (B : Finset (Torus d L)) :=
  (auxSpin p (torusK d L) (amp d L i ∅)).conditionPlus B

def gcRegular (p : Parameters) (d : Dim) (L : Side) : Prop :=
  IsProbabilityMeasure (ambient d L) ∧
  ∀ (i : System) (B : Finset (Torus d L)) (F : Test d L), First 2 F →
    (∀ ω, Integrable F (replicas (gcLaw p i B ω)).toMeasure) ∧
    Integrable (fun ω => ∫ σ, F σ ∂(replicas (gcLaw p i B ω)).toMeasure) (ambient d L)

def gcIntegrateStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), gcCylinderAt d L →
    auxFacts p d L → gcRegular p d L

structure GcExpectation (p : Parameters) (d : Dim) (L : Side) : Prop where
  mono : ∀ (i : System) (B : Finset (Torus d L)) (F G : Test d L),
    First 2 F → First 2 G → (∀ σ, F σ ≤ G σ) → expect p i B F ≤ expect p i B G
  add : ∀ (i : System) (B : Finset (Torus d L)) (F G : Test d L),
    First 2 F → First 2 G →
    expect p i B (fun σ => F σ + G σ) = expect p i B F + expect p i B G
  smul : ∀ (i : System) (B : Finset (Torus d L)) (t : ℝ) (F : Test d L), First 2 F →
    expect p i B (fun σ => t * F σ) = t * expect p i B F
  const : ∀ (i : System) (B : Finset (Torus d L)) (t : ℝ), expect p i B (fun _ => t) = t

def gcLawsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), gcRegular p d L → GcExpectation p d L

def gcExpectationStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L → GcExpectation p d L

end Parisi
