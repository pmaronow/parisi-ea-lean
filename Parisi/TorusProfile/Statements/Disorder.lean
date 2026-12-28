module
public import Parisi.TorusProfile.Statements.Bonds

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi

abbrev TPIndex (d : Dim) (L : Side) := Torus d L × Option (Axis d)

def tpSelect {d : Dim} {L : Side} (b : TPBonds d L) :
    TPIndex d L → Features (Torus d L)
  | (x, none) => .inl x
  | (x, some i) => .inr (b (x, i))

def tpScale {d : Dim} (p : Parameters) : Option (Axis d) → ℝ → ℝ
  | none => fun t => Real.sqrt p.γ * t
  | some _ => id

def tpFactor {d : Dim} (p : Parameters) (j : Option (Axis d)) : Measure ℝ :=
  gaussianReal 0 (match j with
    | none => p.γ.toNNReal
    | some _ => 1)

def tpCouple {d : Dim} {L : Side} (p : Parameters) (b : TPBonds d L)
    (z : Noise (Torus d L)) : Disorder d (Torus d L) :=
  fun x j => tpScale p j (z (tpSelect b (x, j)))

def tpReindexStatement : Prop :=
  ∀ (I J X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (e : J ≃ I), MeasurePreserving (fun z : I → X => z ∘ e)
      (Measure.infinitePi fun _ : I => μ) (Measure.infinitePi fun _ : J => μ)

def tpProjectStatement : Prop :=
  ∀ (I J X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (j : J → I), Function.Injective j → MeasurePreserving (fun z : I → X => z ∘ j)
      (Measure.infinitePi fun _ : I => μ) (Measure.infinitePi fun _ : J => μ)

def tpSelectInjStatement : Prop :=
  ∀ (d : Dim) (L : Side) (b : TPBonds d L), Function.Injective b →
    Function.Injective (tpSelect b)

def tpCoordinateStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (j : Option (Axis d)),
    MeasurePreserving (tpScale p j) standard (tpFactor p j)

def tpScaleVectorStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side),
    MeasurePreserving (fun z : TPIndex d L → ℝ => fun q => tpScale p q.2 (z q))
      (iid (TPIndex d L)).toMeasure
      (Measure.infinitePi fun q : TPIndex d L => tpFactor p q.2)

def tpDisorderStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (b : TPBonds d L), Function.Injective b →
    MeasurePreserving (tpCouple p b) (iid (Features (Torus d L))).toMeasure
      (disorder p d (Torus d L)).toMeasure

end Parisi
