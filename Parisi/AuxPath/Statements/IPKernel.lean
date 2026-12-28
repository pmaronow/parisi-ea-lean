module
public import Parisi.AuxPath.Statements.IPOutput
public import Parisi.Spatial.Interface
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
namespace Parisi
open Spatial

namespace AuxPath.IP

abbrev Energy (d : Dim) (L : Side) := Spin (Torus d L) → ℝ
abbrev TestFn (d : Dim) (L : Side) := Spatial.Path d L → Energy d L

variable {d : Dim} {L : Side}

def smoothInput : Prop :=
  ∀ (d : Dim) (L : Side),
    (∀ (s : ℝ) (j : ℕ), j ≤ depth d →
      ContDiff ℝ ∞ (fun w : Energy d L × Vec d L => backward w.1 s j w.2)) ∧
    (∀ (s : ℝ) (j : ℕ), j < depth d → ∀ (H : Energy d L) (x : Vec d L),
      Integrable (fun y => Real.exp ((((levels d : ℝ) - (j+1 : ℕ)) / levels d) *
        backward H s j (fun a => x a + s * Real.sqrt (delta d) * y a))) (iid (Torus d L)).toMeasure)

def unitTest (F : TestFn d L) : Prop :=
  Measurable (fun w : Spatial.Path d L × Spin (Torus d L) => F w.1 w.2) ∧
    ∀ z σ, |F z σ| ≤ 1

def fieldEnergy (H : Energy d L) (s : ℝ) (z : Spatial.Path d L) : Energy d L :=
  fun σ => H σ + twist (fun _ => s) (pathAt z (depth d)) σ

def base (H : Energy d L) (s : ℝ) (z : Spatial.Path d L) : ℝ :=
  partition (fieldEnergy H s z)

def shifted (H : Energy d L) (s : ℝ) (F : TestFn d L) (t : ℝ) (z : Spatial.Path d L) : ℝ :=
  partition (fun σ => fieldEnergy H s z σ + t * F z σ)

def signedSum (H : Energy d L) (s : ℝ) (F : TestFn d L) (z : Spatial.Path d L) : ℝ :=
  ∑ σ, Real.exp (fieldEnergy H s z σ) * F z σ

def terminalTest (H : Energy d L) (s : ℝ) (F : TestFn d L) (z : Spatial.Path d L) : ℝ :=
  signedSum H s F z / base H s z

def treeK (τ : Tree d L) := τ.1.toMeasure
def treeZ (τ : Tree d L) (v : Leaves d) := Cascade.pathMarks v τ.2

variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]

def logMass (k : Ω → Measure A) (z : Ω → A → Spatial.Path d L) (g : Spatial.Path d L → ℝ)
    (p : Ω) : ℝ := Real.log (∫ a, g (z p a) ∂k p)

def response (k : Ω → Measure A) (z : Ω → A → Spatial.Path d L)
    (H : Energy d L) (s : ℝ) (F : TestFn d L) (p : Ω) : ℝ :=
  (∫ a, signedSum H s F (z p a) ∂k p) / (∫ a, base H s (z p a) ∂k p)

def matched (P : Measure Ω) (k : Ω → Measure A) (z : Ω → A → Spatial.Path d L) : Prop :=
  IsProbabilityMeasure P ∧ (∀ p, IsProbabilityMeasure (k p)) ∧
  Measurable k ∧ Measurable (Function.uncurry z) ∧
  ∃ (Γ : Type) (_ : MeasurableSpace Γ) (R : Measure Γ) (f : Γ → Tree d L) (g : Γ → Ω),
    MeasurePreserving f R (treeLaw d L) ∧ MeasurePreserving g R P ∧
      ∀ᵐ w ∂R, (treeK (f w)).map (treeZ (f w)) = (k (g w)).map (z (g w))

def regular (P : Measure Ω) (k : Ω → Measure A) (z : Ω → A → Spatial.Path d L)
    (H : Energy d L) (s : ℝ) : Prop :=
  ∀ᵐ p ∂P, Integrable (fun a => base H s (z p a)) (k p) ∧
    0 < ∫ a, base H s (z p a) ∂k p

def coupledObservables (P : Measure Ω) (k : Ω → Measure A) (z : Ω → A → Spatial.Path d L)
    (H : Energy d L) (s : ℝ) (F : TestFn d L) : Prop :=
  (∀ t, (∫ p, logMass k z (shifted H s F t) p ∂P) =
    ∫ τ, logMass treeK treeZ (shifted H s F t) τ ∂treeLaw d L) ∧
  (∫ p, response k z H s F p ∂P) = ∫ τ, response treeK treeZ H s F τ ∂treeLaw d L

end AuxPath.IP
open AuxPath.IP

def auxPathIPBaseStatement : Prop :=
  Contracts.AuxKernelStatement →
  ∀ (d : Dim) (L : Side) (H : Energy d L) (s : ℝ),
    regular (treeLaw d L) treeK treeZ H s

def auxPathIPTestStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Energy d L) (s : ℝ) (F : TestFn d L), unitTest F →
    Measurable (base H s) ∧ (∀ z, 0 < base H s z) ∧ Measurable (signedSum H s F) ∧
    Measurable (terminalTest H s F) ∧ (∀ z, |terminalTest H s F z| ≤ 1) ∧
      ∀ t, Measurable (shifted H s F t)

def auxPathIPMeasStatement : Prop :=
  ∀ (d : Dim) (L : Side) (Ω A : Type) [MeasurableSpace Ω] [MeasurableSpace A]
      (k : Ω → Measure A) (z : Ω → A → Spatial.Path d L),
    (∀ p, IsProbabilityMeasure (k p)) → Measurable k → Measurable (Function.uncurry z) →
    ∀ g : Spatial.Path d L → ℝ, Measurable g →
      Measurable (fun p => ∫ a, g (z p a) ∂k p)

def auxPathIPCoupleStatement : Prop :=
  auxPathIPMeasStatement →
  ∀ (d : Dim) (L : Side) (Ω A : Type) [MeasurableSpace Ω] [MeasurableSpace A]
      (P : Measure Ω) (k : Ω → Measure A) (z : Ω → A → Spatial.Path d L),
    matched P k z →
    ∀ (a b : Spatial.Path d L → ℝ) (G : ℝ → ℝ → ℝ),
      Measurable a → Measurable b → Measurable (Function.uncurry G) →
      let u := fun τ => G (∫ v, a (treeZ τ v) ∂treeK τ) (∫ v, b (treeZ τ v) ∂treeK τ)
      let v := fun p => G (∫ w, a (z p w) ∂k p) (∫ w, b (z p w) ∂k p)
      (Integrable v P ↔ Integrable u (treeLaw d L)) ∧
        (∫ p, v p ∂P) = ∫ τ, u τ ∂treeLaw d L

def auxPathIPRegularStatement : Prop :=
  auxPathIPBaseStatement → Contracts.AuxKernelStatement →
  ∀ (d : Dim) (L : Side) (Ω A : Type) [MeasurableSpace Ω] [MeasurableSpace A]
      (P : Measure Ω) (k : Ω → Measure A) (z : Ω → A → Spatial.Path d L),
    matched P k z →
    ∀ (H : Energy d L) (s : ℝ), Measurable (base H s) → regular P k z H s

def auxPathIPFiberStatement : Prop :=
  ∀ (d : Dim) (L : Side) (A : Type) [MeasurableSpace A]
      (μ : Measure A) [IsProbabilityMeasure μ] (z : A → Spatial.Path d L),
    Measurable z → ∀ (H : Energy d L) (s : ℝ) (F : TestFn d L), unitTest F →
    Integrable (fun a => base H s (z a)) μ → 0 < (∫ a, base H s (z a) ∂μ) →
    (∀ t, Integrable (fun a => shifted H s F t (z a)) μ ∧
      0 < (∫ a, shifted H s F t (z a) ∂μ)) ∧
    HasDerivAt (fun t => ∫ a, shifted H s F t (z a) ∂μ)
      (∫ a, signedSum H s F (z a) ∂μ) 0

def auxPathIPLipschitzStatement : Prop :=
  ∀ (d : Dim) (L : Side) (A : Type) [MeasurableSpace A]
      (μ : Measure A) [IsProbabilityMeasure μ] (z : A → Spatial.Path d L),
    Measurable z → ∀ (H : Energy d L) (s : ℝ) (F : TestFn d L), unitTest F →
    (∀ t, Integrable (fun a => shifted H s F t (z a)) μ ∧
      0 < (∫ a, shifted H s F t (z a) ∂μ)) →
    LipschitzWith 1 (fun t => Real.log (∫ a, shifted H s F t (z a) ∂μ))

def auxPathIPOuterStatement : Prop :=
  auxPathIPMeasStatement → auxPathIPTestStatement → auxPathIPFiberStatement →
  auxPathIPLipschitzStatement →
  ∀ (d : Dim) (L : Side) (Ω A : Type) [MeasurableSpace Ω] [MeasurableSpace A]
      (P : Measure Ω) (k : Ω → Measure A) (z : Ω → A → Spatial.Path d L),
    matched P k z → ∀ (H : Energy d L) (s : ℝ) (F : TestFn d L), unitTest F →
    regular P k z H s → Integrable (logMass k z (base H s)) P →
    (∀ t, Integrable (logMass k z (shifted H s F t)) P) ∧
    HasDerivAt (fun t => ∫ p, logMass k z (shifted H s F t) p ∂P)
      (∫ p, response k z H s F p ∂P) 0

def auxPathIPAnalyticStatement : Prop :=
  ∀ (d : Dim) (L : Side) (Ω A : Type) [MeasurableSpace Ω] [MeasurableSpace A]
      (P : Measure Ω) (k : Ω → Measure A) (z : Ω → A → Spatial.Path d L),
    matched P k z → ∀ (H : Energy d L) (s : ℝ),
    regular P k z H s ∧
    (Integrable (logMass k z (base H s)) P ↔
      Integrable (logMass treeK treeZ (base H s)) (treeLaw d L)) ∧
    (∫ p, logMass k z (base H s) p ∂P) =
      (∫ τ, logMass treeK treeZ (base H s) τ ∂treeLaw d L) ∧
    ∀ F : TestFn d L, unitTest F →
      coupledObservables P k z H s F ∧
      (Integrable (logMass k z (base H s)) P →
        (∀ t, Integrable (logMass k z (shifted H s F t)) P) ∧
        HasDerivAt (fun t => ∫ p, logMass k z (shifted H s F t) p ∂P)
          (∫ p, response k z H s F p ∂P) 0)

end Parisi
