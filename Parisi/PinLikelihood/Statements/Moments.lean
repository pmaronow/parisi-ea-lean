module
public import Parisi.PinLikelihood.Statements.Images

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def plZipStatement : Prop :=
  ∀ (V : Type) [Fintype V],
    MeasurePreserving (fun (z : plTwin V → ℝ) (y : V) => (z (.inl y), z (.inr y)))
      (iid (plTwin V)).toMeasure (Measure.pi fun _ : V => standard.prod standard)

def plZipLawStatement : Prop := plIidStatement → plZipStatement

def plTensorStatement : Prop :=
  plZipStatement →
  ∀ (V : Type) [Fintype V] (f : V → ℝ × ℝ → ℝ),
    (∀ y, Measurable (f y)) → (∀ y, Integrable (f y) (standard.prod standard)) →
    let μ := (iid (plTwin V)).toMeasure
    let F := fun z : plTwin V → ℝ => ∏ y, f y (z (.inl y), z (.inr y))
    Integrable F μ ∧ (∫ z, F z ∂μ) = ∏ y, ∫ w, f y w ∂standard.prod standard

def plTransferIntegralStatement : Prop :=
  ∀ (I J K : Type) (f : (I → ℝ) → K → ℝ) (g : (J → ℝ) → K → ℝ), plSameLaw f g →
    ∀ H : (K → ℝ) → ℝ, Measurable H → Integrable (H ∘ g) (iid J).toMeasure →
    Integrable (H ∘ f) (iid I).toMeasure ∧
      (∫ z, H (f z) ∂(iid I).toMeasure) = ∫ z, H (g z) ∂(iid J).toMeasure

def plSiteProductStatement : Prop :=
  plShiftEvalStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (z : Noise (Torus d L)),
    likelihood p B z =
      ∏ y, plSite p.γ (plV p B y) (z (.inl y)) (plShift p B y z)

def plPowerProductStatement : Prop :=
  ∀ (V : Type) [Fintype V] (u : V → ℝ), (∀ y, 0 ≤ u y) → ∀ q : ℝ,
    Real.rpow (∏ y, u y) q = ∏ y, Real.rpow (u y) q

def plObserve (p : Parameters) (B : Finset (Torus d L)) (q : ℝ)
    (w : plTwin (Torus d L) → ℝ) : ℝ :=
  ∏ y, Real.rpow (plSite p.γ (plV p B y) (w (.inl y)) (w (.inr y))) q

def plObserveEvalStatement : Prop :=
  plPowerProductStatement → plVarianceNonnegStatement → plShiftEvalStatement →
    plSiteProductStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (q : ℝ),
    Measurable (plObserve p B q) ∧
    (fun z => Real.rpow (likelihood p B z) q) = plObserve p B q ∘ plJoint p B

def plRadii (p : Parameters) (B : Finset (Torus d L)) (y : Torus d L) : ℝ :=
  plRadius p.γ (plV p B y)

def plExterior (p : Parameters) (B : Finset (Torus d L)) (y : Torus d L) : ℝ :=
  plRadius p.γ (tiltVar p B y)

def plUnmaskStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (q : ℝ),
    ((∀ y ∉ B, q * plExterior p B y < 1) ↔ (∀ y, q * plRadii p B y < 1)) ∧
    (∏ y, plMoment q (plRadii p B y)) = ∏ y ∈ Bᶜ, plMoment q (plExterior p B y)

def plFreshMomentStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (q : ℝ),
    0 < q → (∀ y, q * plRadii p B y < 1) →
    let μ := (iid (plTwin (Torus d L))).toMeasure
    Integrable (plObserve p B q ∘ plFresh p B) μ ∧
    (∫ z, plObserve p B q (plFresh p B z) ∂μ) = ∏ y, plMoment q (plRadii p B y)

def plExactStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (q : ℝ),
    0 < q → (∀ y ∉ B, q * plExterior p B y < 1) →
    let μ := (iid (Features (Torus d L))).toMeasure
    Integrable (fun z => Real.rpow (likelihood p B z) q) μ ∧
    (∫ z, Real.rpow (likelihood p B z) q ∂μ) = ∏ y ∈ Bᶜ, plMoment q (plExterior p B y)

def plNormStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    let μ := (iid (Features (Torus d L))).toMeasure
    Integrable (likelihood p B) μ ∧ (∫ z, likelihood p B z ∂μ) = 1

def plOneStatement : Prop :=
  plExactStatement → plVarianceNonnegStatement → plScalesStatement → plNormStatement

def plHalfStatement : Prop :=
  plPointVarianceStatement → plVarianceNonnegStatement → plScalesStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (q : ℝ),
    q^2 * p.t * B.card ≤ p.γ * d.val →
    ∀ y, q^2 * plRadii p B y ^ 2 ≤ 1/2 ∧ q * plRadii p B y < 1

def plExponentSumStatement : Prop :=
  plSumVarianceStatement → plProfileStatement → plVarianceNonnegStatement → plScalesStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (q : ℝ),
    (∑ y, q^2 * plRadii p B y ^ 2) ≤ q^2 * p.t * B.card / p.γ

def plRootBoundStatement : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → 1 / Real.sqrt (1 - x) ≤ Real.exp x

def plSiteBoundStatement : Prop :=
  plRootBoundStatement → ∀ q r : ℝ, 0 < q → 0 ≤ r → r < 1 → q^2 * r^2 ≤ 1/2 →
    0 ≤ plMoment q r ∧ plMoment q r ≤ Real.exp (q^2 * r^2)

def plProductBoundStatement : Prop :=
  plSiteBoundStatement → plRootBoundStatement →
  ∀ (V : Type) [Fintype V] (r : V → ℝ) (q M : ℝ), 0 < q →
    (∀ y, 0 ≤ r y ∧ r y < 1) → (∀ y, q^2 * r y ^ 2 ≤ 1/2) →
    (∑ y, q^2 * r y ^ 2) ≤ M → (∏ y, plMoment q (r y)) ≤ Real.exp M

def plBoundStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (q : ℝ),
    0 < q → q^2 * p.t * B.card ≤ p.γ * d.val →
    let μ := (iid (Features (Torus d L))).toMeasure
    Integrable (fun z => Real.rpow (likelihood p B z) q) μ ∧
    (∫ z, Real.rpow (likelihood p B z) q ∂μ) ≤ Real.exp (q^2 * p.t * B.card / p.γ)

end Parisi
