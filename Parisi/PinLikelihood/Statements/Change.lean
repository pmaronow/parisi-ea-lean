module
public import Parisi.PinLikelihood.Statements.Moments

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace Parisi
open Spatial

def plWeighted {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → ℝ) : Measure Ω :=
  μ.withDensity fun z => ENNReal.ofReal (u z)

def plMassStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → ℝ) (A : Ω → Ω),
    Measurable A → (∀ z, 0 ≤ u z) → Integrable u μ →
    ∀ S : Set Ω, MeasurableSet S →
      ((plWeighted μ u).map A) S =
        ENNReal.ofReal (∫ z, u z * S.indicator (fun _ => (1 : ℝ)) (A z) ∂μ)

def plTransportStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → ℝ) (A : Ω → Ω),
    Measurable u → (∀ z, 0 ≤ u z) → MeasurePreserving A (plWeighted μ u) μ →
    ∀ H : Ω → ℝ, Measurable H → Integrable H μ →
      Integrable (fun z => u z * H (A z)) μ ∧
      (∫ z, u z * H (A z) ∂μ) = ∫ z, H z ∂μ

def plAffineMap {V : Type} (a b h : V → ℝ) : V → ℝ := fun y => a y * h y + b y
def plAffineProd {V : Type} [Fintype V] (a b h : V → ℝ) : ℝ :=
  ∏ y, plAffine (a y) (b y) (h y)

def plBoxStatement : Prop :=
  plAffineScalarStatement → plIidStatement →
  ∀ (V : Type) [Fintype V] (a b : V → ℝ), (∀ y, 0 < a y) →
    ∀ s : V → Set ℝ, (∀ y, MeasurableSet (s y)) →
      (∫ h, plAffineProd a b h *
        (Set.pi Set.univ s).indicator (fun _ => (1 : ℝ)) (plAffineMap a b h)
        ∂(iid V).toMeasure) = ∏ y, standard.real (s y)

def plAffineIntegrableStatement : Prop :=
  plAffineScalarStatement → plIidStatement →
  ∀ (V : Type) [Fintype V] (a b : V → ℝ), (∀ y, 0 < a y) →
    Integrable (plAffineProd a b) (iid V).toMeasure

def plAffinePiStatement : Prop :=
  plMassStatement → plBoxStatement → plAffineIntegrableStatement →
  plAffineScalarStatement → plIidStatement →
  ∀ (V : Type) [Fintype V] (a b : V → ℝ), (∀ y, 0 < a y) →
    let μ := (iid V).toMeasure
    MeasurePreserving (plAffineMap a b) (plWeighted μ (plAffineProd a b)) μ

def plAffineTestStatement : Prop :=
  ∀ (V : Type) [Fintype V] (a b : V → ℝ), (∀ y, 0 < a y) →
    ∀ H : (V → ℝ) → ℝ, Measurable H → (∀ h, |H h| ≤ 1) →
      (∫ h, plAffineProd a b h * H (plAffineMap a b h) ∂(iid V).toMeasure) =
        ∫ h, H h ∂(iid V).toMeasure

def plSplitStatement : Prop :=
  plIidStatement →
  ∀ (V E : Type) [Fintype V] [Fintype E],
    MeasurePreserving (fun w : (V → ℝ) × (E → ℝ) => Sum.elim w.1 w.2)
      ((iid V).toMeasure.prod (iid E).toMeasure) (iid (V ⊕ E)).toMeasure

def plGlueStatement : Prop :=
  plSplitStatement → plIidStatement →
  ∀ (V E : Type) [Fintype V] [Fintype E] (u : (V ⊕ E → ℝ) → ℝ)
      (A : (V ⊕ E → ℝ) → (V ⊕ E → ℝ)),
    Measurable u → Integrable u (iid (V ⊕ E)).toMeasure → Measurable A →
    ∀ H : (V ⊕ E → ℝ) → ℝ, Measurable H → (∀ z, |H z| ≤ 1) →
    (∀ e : E → ℝ,
      (∫ h, u (Sum.elim h e) * H (A (Sum.elim h e)) ∂(iid V).toMeasure) =
        ∫ h, H (Sum.elim h e) ∂(iid V).toMeasure) →
    (∫ z, u z * H (A z) ∂(iid (V ⊕ E)).toMeasure) =
      ∫ z, H z ∂(iid (V ⊕ E)).toMeasure

def plMapTestStatement : Prop :=
  plMassStatement →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → ℝ) (A : Ω → Ω), Measurable A → (∀ z, 0 ≤ u z) → Integrable u μ →
    (∀ H : Ω → ℝ, Measurable H → (∀ z, |H z| ≤ 1) →
      (∫ z, u z * H (A z) ∂μ) = ∫ z, H z ∂μ) →
    MeasurePreserving A (plWeighted μ u) μ

variable {d : Dim} {L : Side}

def plA (p : Parameters) (B : Finset (Torus d L)) (z : Noise (Torus d L)) :
    Noise (Torus d L) :=
  Sum.elim (fun y => plSlope p.γ (plV p B y) * z (.inl y) +
    plShift p B y z / Real.sqrt (p.γ + plV p B y)) (fun e => z (.inr e))

def plRegularStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    Measurable (plA p B) ∧ Measurable (likelihood p B) ∧
      ∀ z, 0 ≤ likelihood p B z

def plFixedEdgeStatement : Prop :=
  plSiteProductStatement → plShiftEvalStatement → plStandardizeStatement →
  plVarianceNonnegStatement → plScalesStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (e : Edge (Torus d L) → ℝ),
    ∃ a b : Torus d L → ℝ, (∀ y, 0 < a y) ∧
      ∀ h : Torus d L → ℝ, plA p B (Sum.elim h e) = Sum.elim (plAffineMap a b h) e ∧
        likelihood p B (Sum.elim h e) = plAffineProd a b h

def plReconstructStatement : Prop :=
  plVarianceNonnegStatement → plScalesStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) z,
    plR p B (plA p B z) = plT p B z ∧ ∀ c ∈ incident B, plA p B z c = z c

def plChangedStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    let μ := (iid (Features (Torus d L))).toMeasure
    MeasurePreserving (plA p B) (plWeighted μ (likelihood p B)) μ

end Parisi
