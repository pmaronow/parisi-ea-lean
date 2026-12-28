module
public import Parisi.PinLikelihood.Statements.Change
public import Parisi.PinLikelihood.Statements.Pin

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial

def plDisjointStatement : Prop :=
  plIidStatement →
  ∀ (I : Type) [Fintype I] [DecidableEq I] (S : Finset I) (W H : (I → ℝ) → ℝ),
    Measurable W → Measurable H → Integrable W (iid I).toMeasure → (∀ z, |H z| ≤ 1) →
    (∀ z w, (∀ c ∈ S, z c = w c) → W z = W w) →
    (∀ z w, (∀ c ∈ Sᶜ, z c = w c) → H z = H w) →
    let μ := (iid I).toMeasure
    (∫ z, W z * H z ∂μ) = (∫ z, W z ∂μ) * ∫ z, H z ∂μ

def plOutsideStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (z w : Noise (Torus d L)), (∀ c ∈ (incident B)ᶜ, z c = w c) → plR p B z = plR p B w

def plNoiseFactorStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (W f : Noise (Torus d L) → ℝ),
    incidentWeight B W → Integrable W (iid (Features (Torus d L))).toMeasure →
    Measurable f → (∀ z, |f z| ≤ 1) → (∀ z, f z = f (plT p B z)) →
    let μ := (iid (Features (Torus d L))).toMeasure
    Integrable (fun z => likelihood p B z * W z) μ ∧
    (∫ z, likelihood p B z * W z * f z ∂μ) = (∫ z, W z ∂μ) * ∫ z, f z ∂μ

def plAverage {d : Dim} {L : Side} (F : Env d L → ℝ) (z : Noise (Torus d L)) : ℝ :=
  ∫ τ, F (z,τ) ∂treeLaw d L

def plTreeTestStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Env d L → ℝ),
    Measurable F → (∀ ω, |F ω| ≤ 1) →
    Measurable (plAverage F) ∧ (∀ z, |plAverage F z| ≤ 1) ∧
      (∫ z, plAverage F z ∂(iid (Features (Torus d L))).toMeasure) =
        ∫ ω, F ω ∂ambient d L

def plTreeWeightStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Env d L → ℝ) (D : Noise (Torus d L) → ℝ),
    Measurable F → (∀ ω, |F ω| ≤ 1) →
    Integrable D (iid (Features (Torus d L))).toMeasure →
    Integrable (fun ω => D ω.1 * F ω) (ambient d L) ∧
    (∫ ω, D ω.1 * F ω ∂ambient d L) =
      ∫ z, D z * plAverage F z ∂(iid (Features (Torus d L))).toMeasure

def plIntegrableFactorStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (F : Law (Spin (Torus d L)) → ℝ) (W : Noise (Torus d L) → ℝ),
    Measurable F → (∀ G, |F G| ≤ 1) → incidentWeight B W →
    Integrable W (iid (Features (Torus d L))).toMeasure →
    let h := fun ω : Env d L => likelihood p B ω.1 * W ω.1 * F (plG p B i ω)
    Integrable h (ambient d L) ∧
    (∫ ω, h ω ∂ambient d L) =
      (∫ z, W z ∂(iid (Features (Torus d L))).toMeasure) * ∫ ω, F (plG p B i ω) ∂ambient d L

def plFactorStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (F : Law (Spin (Torus d L)) → ℝ) (W : Noise (Torus d L) → ℝ),
    Measurable F → (∀ G, |F G| ≤ 1) → incidentWeight B W → (∀ z, |W z| ≤ 1) →
    (∫ ω, likelihood p B ω.1 * W ω.1 * F (plG p B i ω) ∂ambient d L) =
      (∫ z, W z ∂(iid (Features (Torus d L))).toMeasure) * ∫ ω, F (plG p B i ω) ∂ambient d L

end Parisi
