module
public import Parisi.Profile.Statements.Blocks
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts Cascade

def profileIncidentLawStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    ValidProfile K → ∀ τ : Spin (Outside i),
    MeasurePreserving (fun g => incident p K i g τ) (iid (Outside i)).toMeasure
      (gaussianReal 0 (p.t * row K i).toNNReal)

def profileNormalCoshStatement : Prop :=
  ∀ (v : ℝ), 0 ≤ v → ∀ h : ℝ,
    Integrable (fun y => 2 * Real.cosh (h + y)) (gaussianReal 0 v.toNNReal) ∧
    (∫ y, 2 * Real.cosh (h + y) ∂gaussianReal 0 v.toNNReal) =
      2 * Real.cosh h * Real.exp (v / 2)

def profileSpinCoshStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    ValidProfile K → ∀ (h : ℝ) (τ : Spin (Outside i)),
    Integrable (fun g => 2 * Real.cosh (h + incident p K i g τ)) (iid (Outside i)).toMeasure ∧
    (∫ g, 2 * Real.cosh (h + incident p K i g τ) ∂(iid (Outside i)).toMeasure) =
      2 * Real.cosh h * Real.exp (p.t * row K i / 2)

def profileMixFiniteStatement : Prop :=
  ∀ (T B : Type) [MeasurableSpace T] [MeasurableSpace B] [Fintype T]
    [MeasurableSingletonClass T] (G : Law T) (ρ : Measure B) [IsProbabilityMeasure ρ]
    (f : T → B → ℝ) (m : ℝ), (∀ τ b, 0 < f τ b) →
    (∀ τ, Integrable (f τ) ρ ∧ (∫ b, f τ b ∂ρ) = m) →
    (∀ b, 0 < ∫ τ, f τ b ∂G.toMeasure) ∧
    Integrable (fun b => ∫ τ, f τ b ∂G.toMeasure) ρ ∧
    (∫ b, ∫ τ, f τ b ∂G.toMeasure ∂ρ) = m

def profileConstantFibersStatement : Prop :=
  ∀ (A B : Type) [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ρ : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (F : ℝ → A × B → ℝ) (h m : ℝ), Measurable (fun x : ℝ × A × B => F x.1 x.2) →
    (∀ a, (∀ b, 0 < F h (a,b)) ∧ Integrable (fun b => F h (a,b)) ρ ∧
      (∫ b, F h (a,b) ∂ρ) = m) →
    (∀ x, 0 < F h x) ∧ Integrable (F h) (μ.prod ρ) ∧ (∫ x, F h x ∂μ.prod ρ) = m

def profileCoshFiberStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    ValidProfile K → ∀ (h : ℝ) (a : Noise (Outside i)),
    (∀ g, 0 < profileCosh p K i h (a,g)) ∧
    Integrable (fun g => profileCosh p K i h (a,g)) (iid (Outside i)).toMeasure ∧
    (∫ g, profileCosh p K i h (a,g) ∂(iid (Outside i)).toMeasure) =
      2 * Real.cosh h * Real.exp (p.t * row K i / 2)

def profileCoshMomentStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    ValidProfile K → ∀ h,
    (∀ e, 0 < profileCosh p K i h e) ∧
    Integrable (profileCosh p K i h) (profileEnvMeasure i) ∧
    (∫ e, profileCosh p K i h e ∂profileEnvMeasure i) =
      2 * Real.cosh h * Real.exp (p.t * row K i / 2)

def profileLogMeanStatement : Prop :=
  ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (X : A → ℝ) (b v : ℝ), 0 < b → (∀ x, 0 < X x) →
    Integrable X μ → Integrable (fun x => Real.log (X x)) μ →
    (∫ x, X x ∂μ) = b * Real.exp v →
    (∫ x, Real.log (X x) ∂μ) ≤ Real.log b + v

def profileSiteBoundsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
    (i : V) (C : Radius), ValidProfile K → row K i ≤ C.val → ∀ h,
    Real.log (2 * Real.cosh h) ≤ siteI p K i h ∧
    siteI p K i h ≤ Real.log (2 * Real.cosh h) + p.t * row K i / 2

end Parisi
