module
public import Parisi.PinCoefficients.Statements.Base

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace Parisi
open Spatial

namespace PC

variable {d : Dim} {L : Side}

def gridSites (B : Finset (Torus d L)) : Finset (Torus d L) :=
  B ∪ B.biUnion (fun x => (neighbors x).val)

def gridSupport (B : Finset (Torus d L)) : Finset (Features (Torus d L)) :=
  incident B ∪ (gridSites B).image Sum.inl

def gridWeight (p : Parameters) (B : Finset (Torus d L))
    (W : Noise (Torus d L) → ℝ) (y : B → ℝ) (z : Noise (Torus d L)) : ℝ :=
  density (scaleAt p B y) z * (likelihood p B z * W z)

def gridTest (F : Spin (Torus d L) → ℝ) (P : Noise (Torus d L) → ℝ) :
    DisorderTest d L := fun z σ => P z * F (σ 0)

def gridRange (p : Parameters) (d : Dim) (b : ℕ) : Prop :=
  tau d * ((b:ℝ)+1) ≤ 1 ∧ (8:ℝ)^2 * p.t * b ≤ p.γ * d.val

def gridCost (p : Parameters) (d : Dim) (b : ℕ) : ℝ :=
  Real.exp (8 * p.t * b / p.γ + 7 * b * (Real.log d.val)^4 / (8 * p.γ))

def gridRaw (C R : ℝ) (d : Dim) (b : ℕ) : ℝ :=
  C * Real.rpow (kappa d) (1/4:ℝ) * Real.sqrt (5 * (d.val:ℝ) * b) + R * b * kappa d

def gridMajorant (C R : ℝ) (d : Dim) : ℝ :=
  Real.exp (Real.log (3*C+R) + Real.log d.val - (Real.log d.val)^5 / 4)

def gridCauchy {X : Type} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ f g : X → ℝ, Measurable f → Measurable g → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    Integrable (fun x => f x ^ 2) μ → Integrable (fun x => g x ^ 2) μ →
    Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ)

def gridRoot (w u v : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt w * Real.sqrt (Real.sqrt u * Real.sqrt v))

def gridBound (P : Noise (Torus d L) → ℝ) (M : ℝ) : Prop :=
  let μ := (iid (Features (Torus d L))).toMeasure
  Measurable P ∧ Integrable (fun z => P z ^ 2) μ ∧ Real.sqrt (∫ z, P z ^ 2 ∂μ) ≤ M

def gridEnvelope (T : DisorderTest d L) (M : ℝ) : Prop :=
  let μ := (iid (Features (Torus d L))).toMeasure
  Measurable (Function.uncurry T) ∧ (∀ z, First 1 (T z)) ∧
    Integrable (fun z => envelope 1 T z ^ 2) μ ∧ Integrable (envelope 1 T) μ ∧
    Real.sqrt (∫ z, envelope 1 T z ^ 2 ∂μ) ≤ M ∧ (∫ z, envelope 1 T z ∂μ) ≤ M

def gridActive (p : Parameters) (B : Finset (Torus d L)) : Prop :=
  (gridSupport B).card ≤ 5 * d.val * B.card ∧
    ∀ c ∈ gridSupport B, 0 < amplitudes p (torusK d L) c

def gridInactive (p : Parameters) (B : Finset (Torus d L)) : Prop :=
  ∀ x ∉ gridSites B, tiltVar p B x = 0 ∧ ∀ z, tiltField p B x z = 0

def gridInvariant (p : Parameters) (B : Finset (Torus d L))
    (W : Noise (Torus d L) → ℝ) (y : B → ℝ) : Prop :=
  ∀ z, likelihood p B (z + scaleAt p B y) * W (z + scaleAt p B y) =
    likelihood p B z * W z

def gridSample (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (P : Noise (Torus d L) → ℝ) : Prop :=
  ∀ e : Env d L, (∫ σ, gridTest F P e.1 σ
    ∂(replicas ((auxSpin p (torusK d L) (amp d L i B)).conditionPlus ∅ e)).toMeasure) =
    P e.1 * value p i B F e

def gridChanged (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ) (y : B → ℝ) : Prop :=
  Integrable (fun e => likelihood p B e.1 * W e.1 *
    value p i B F (PC.move (scaleAt p B y) e)) (ambient d L) ∧
  gridMean p i B F W y = samples p i ∅ B (gridTest F (gridWeight p B W y))

end PC
open PC

def PCGridRangeStatement : Prop :=
  ∀ p : Parameters, ∀ᶠ d : Dim in atTop, ∀ b : ℕ,
    (b:ℝ) ≤ Real.sqrt (Real.log d.val) → gridRange p d b

def PCGridScaleStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (y : B → ℝ),
    tau d * ((B.card:ℝ)+1) ≤ 1 → (∀ x, 1 ≤ y x ∧ y x ≤ (B.card:ℝ)+1) →
    (∑ c, scaleAt p B y c ^ 2) ≤ B.card * (Real.log d.val)^4 / (4 * p.γ)

def PCGridEighthStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Noise (Torus d L)),
    let μ := (iid (Features (Torus d L))).toMeasure
    let b := fun c => 8 * a c
    (Integrable (fun z => Real.exp (∑ c, b c * z c)) μ ∧
      (∫ z, Real.exp (∑ c, b c * z c) ∂μ) = Real.exp ((∑ c, b c ^ 2) / 2)) →
    Measurable (PC.density a) ∧ Integrable (fun z => PC.density a z ^ 8) μ ∧
      (∫ z, PC.density a z ^ 8 ∂μ) = Real.exp (28 * ∑ c, a c ^ 2)

def PCGridCauchyStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X), gridCauchy μ

def PCGridProductStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X), gridCauchy μ →
    ∀ W U A : X → ℝ, Measurable W → Measurable U → Measurable A →
    Integrable (fun z => W z ^ 4) μ → Integrable (fun z => Real.rpow (U z) 8) μ →
    Integrable (fun z => A z ^ 8) μ →
    let P := fun z => A z * (U z * W z)
    Measurable P ∧ Integrable (fun z => P z ^ 2) μ ∧
      Real.sqrt (∫ z, P z ^ 2 ∂μ) ≤ gridRoot (∫ z, W z ^ 4 ∂μ)
        (∫ z, Real.rpow (U z) 8 ∂μ) (∫ z, A z ^ 8 ∂μ)

def PCGridCostStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (b : ℕ) (w u v s : ℝ),
    u ≤ Real.exp ((8:ℝ)^2 * p.t * b / p.γ) →
    v = Real.exp (28 * s) → s ≤ b * (Real.log d.val)^4 / (4 * p.γ) →
    0 ≤ w → gridRoot w u v ≤ Real.rpow w (1/4:ℝ) * gridCost p d b

def PCGridBoundStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    likelihoodFacts p B → gridRange p d B.card →
    ∀ (W : Noise (Torus d L) → ℝ) (y : B → ℝ), incidentWeight B W →
    Integrable (fun z => W z ^ 4) (iid (Features (Torus d L))).toMeasure →
    (∀ x, 1 ≤ y x ∧ y x ≤ (B.card:ℝ)+1) →
    gridBound (gridWeight p B W y) (fourth W * gridCost p d B.card)

def PCGridInactiveStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    (∀ x y : Torus d L, torusDist x y = torusDist y x) →
    (∀ x y : Torus d L, y ∈ (neighbors x).val ↔ torusDist x y = 1) →
    gridInactive p B

def PCGridSupportStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    (∀ x : Torus d L, (neighbors x).val.card = 2 * d.val) →
    (incident B).card ≤ 2 * d.val * B.card → gridActive p B

def PCGridLocalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    gridInactive p B →
    ∀ (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ) (y : B → ℝ),
    incidentWeight B W → ByNoise (gridSupport B) (gridTest F (gridWeight p B W y))

def PCGridInvariantStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (W : Noise (Torus d L) → ℝ) (y : B → ℝ), incidentWeight B W → gridInvariant p B W y

def PCGridReplicaStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))) (F : Spin (Torus d L) → ℝ) (c : ℝ),
    (∫ σ, c * F (σ 0) ∂(replicas (pinned G ∅)).toMeasure) =
      c * ∫ σ, F σ ∂G.toMeasure

def PCGridBoltzmannStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (F : Spin (Torus d L) → ℝ) (e : Env d L),
    (∫ σ, F σ ∂((auxSpin p (torusK d L) (amp d L i B)).realized e).toMeasure) =
      value p i B F e

def PCGridSampleStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (F : Spin (Torus d L) → ℝ) (P : Noise (Torus d L) → ℝ),
    gridSample p i B F P

def PCGridChangeStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ)
    (y : B → ℝ) (M : ℝ),
    IsProbabilityMeasure (treeLaw d L) → Measurable (likelihood p B) → Measurable W →
    Measurable (value p i B F) → (∀ e, |value p i B F e| ≤ 1) →
    gridBound (gridWeight p B W y) M → gridInvariant p B W y →
    gridSample p i B F (gridWeight p B W y) →
    (let a := scaleAt p B y
     ∀ G : Env d L → ℝ, Measurable G →
       (Integrable (fun e => G (PC.move a e)) (ambient d L) ↔
         Integrable (fun e => PC.density a e.1 * G e) (ambient d L)) ∧
       (∫ e, G (PC.move a e) ∂ambient d L) =
         ∫ e, PC.density a e.1 * G e ∂ambient d L) →
    gridChanged p i B F W y

def PCGridEnvelopeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Spin (Torus d L) → ℝ) (P : Noise (Torus d L) → ℝ)
    (M : ℝ), gridCauchy (iid (Features (Torus d L))).toMeasure →
    (∀ σ, |F σ| ≤ 1) → gridBound P M → gridEnvelope (gridTest F P) M

def PCGridCompareStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (C R : ℝ), 0 < C → 0 < R →
    singleTransfer p C d L → removalBound p R d L →
    ∀ (B : Finset (Torus d L)) (T : DisorderTest d L) (M : ℝ),
    gridActive p B → ByNoise (gridSupport B) T → gridEnvelope T M →
    |samples p .auxiliary ∅ B T - samples p .original ∅ B T| ≤
      gridRaw C R d B.card * M

def PCGridPrefactorStatement : Prop :=
  ∀ C R : ℝ, 0 < C → 0 < R → ∀ᶠ d : Dim in atTop, ∀ b : ℕ,
    (b:ℝ) ≤ Real.sqrt (Real.log d.val) → gridRaw C R d b ≤ gridMajorant C R d

def PCGridExponentStatement : Prop :=
  ∀ (p : Parameters) (C R : ℝ), 0 < C → 0 < R → ∀ᶠ d : Dim in atTop, ∀ b : ℕ,
    (b:ℝ) ≤ Real.sqrt (Real.log d.val) →
    gridMajorant C R d * gridCost p d b ≤ Real.exp (-(Real.log d.val)^5 / 8)

def PCGridAtStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (C R : ℝ), 0 < C → 0 < R →
    singleTransfer p C d L → removalBound p R d L →
    ∀ (B : Finset (Torus d L)), likelihoodFacts p B → gridRange p d B.card →
    ∀ (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ) (y : B → ℝ),
      (∀ σ, |F σ| ≤ 1) → incidentWeight B W →
      Integrable (fun z => W z ^ 4) (iid (Features (Torus d L))).toMeasure →
      (∀ x, 1 ≤ y x ∧ y x ≤ (B.card:ℝ)+1) →
      |gridMean p .auxiliary B F W y - gridMean p .original B F W y| ≤
        gridRaw C R d B.card * (fourth W * gridCost p d B.card)

end Parisi
