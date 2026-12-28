module
public import Parisi.PinCoefficients.Statements.Base

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open Parisi.Spatial
namespace Parisi

namespace PC

def scalarShift (t : ℝ) : Prop :=
  let μ := gaussianReal 0 1
  let r := fun x : ℝ => Real.exp (t * x - t ^ 2 / 2)
  Integrable r μ ∧ ∀ S : Set ℝ, MeasurableSet S →
    μ.map (fun x => x + t) S = ENNReal.ofReal (∫ x in S, r x ∂μ)

variable {d : Dim} {L : Side}

def noiseShift (a : Noise (Torus d L)) : Prop :=
  let μ := (iid (Features (Torus d L))).toMeasure
  Measurable (fun z : Noise (Torus d L) => z + a) ∧ Measurable (density a) ∧
    μ.map (fun z => z + a) = μ.withDensity (fun z => ENNReal.ofReal (density a z))

def envShift (a : Noise (Torus d L)) : Prop :=
  Measurable (move a) ∧ Measurable (fun e : Env d L => density a e.1) ∧
    (ambient d L).map (move a) =
      (ambient d L).withDensity (fun e => ENNReal.ofReal (density a e.1))

end PC

def PCGridScalarStatement : Prop :=
  ∀ t : ℝ, PC.scalarShift t

def PCGridTensorStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Noise (Torus d L)),
    (∀ c, PC.scalarShift (a c)) → PC.noiseShift a

def PCGridAmbientStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Noise (Torus d L)), PC.noiseShift a → PC.envShift a

def PCGridChangeVariablesStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (T : X → X) (r : X → ℝ),
    Measurable T → Measurable r → (∀ x, 0 ≤ r x) →
    μ.map T = μ.withDensity (fun x => ENNReal.ofReal (r x)) →
    ∀ G : X → ℝ, Measurable G →
      (Integrable (fun x => G (T x)) μ ↔ Integrable (fun x => r x * G x) μ) ∧
      (∫ x, G (T x) ∂μ) = ∫ x, r x * G x ∂μ

def PCGridShiftLawStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Noise (Torus d L)), PC.envShift a

end Parisi
