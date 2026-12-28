module
public import Parisi.PinCoefficients.Statements.Selector
public import Parisi.PinCoefficients.Statements.Grid

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial
namespace PC

variable {d : Dim} {L : Side}

def weightOK (B : Finset (Torus d L)) (W : Noise (Torus d L) → ℝ) : Prop :=
  incidentWeight B W ∧ Integrable (fun z => W z ^ 4) (iid (Features (Torus d L))).toMeasure

def pinVec (p : Parameters) (B : Finset (Torus d L)) (β : B → ℕ) : Noise (Torus d L) :=
  fun c => match c with
  | .inl x => if h : x ∈ B then -2 * Real.sqrt p.γ * (β ⟨x,h⟩ : ℝ) else 0
  | .inr _ => 0

def regular (p : Parameters) (B : Finset (Torus d L)) (G : Env d L → ℝ) : Prop :=
  Measurable G ∧ ∀ (β : B → ℕ) e, G (move (pinVec p B β) e) = G e

def sumCost (p : Parameters) (b k : ℕ) : ℝ :=
  (2:ℝ)^b * Real.exp (4 * p.t * (k:ℝ)^2 * b)

def capCost (p : Parameters) (b k : ℕ) : ℝ :=
  sumCost p b k * (2:ℝ)^b * Real.exp (2 * p.γ * (k:ℝ)^2 * b)

def penalty (p : Parameters) (b q : ℕ) : ℝ :=
  if b = 0 then 0 else count b q * ((b:ℝ)+1)^(q+1) * capCost p b (q+1)

def major (p : Parameters) (i : System) (B : Finset (Torus d L)) (W : Noise (Torus d L) → ℝ)
    (k : ℕ) (e : Env d L) : ℝ :=
  likelihood p B e.1 * |W e.1| * capN p i B k e

def wc (p : Parameters) (i : System) (B : Finset (Torus d L)) (F : Spin (Torus d L) → ℝ)
    (W : Noise (Torus d L) → ℝ) (β : B → ℕ) (e : Env d L) : ℝ :=
  likelihood p B e.1 * W e.1 * coeff p i B F β e

def coeffMean (p : Parameters) (i : System) (B : Finset (Torus d L)) (F : Spin (Torus d L) → ℝ)
    (W : Noise (Torus d L) → ℝ) (β : B → ℕ) : ℝ :=
  ∫ e, wc p i B F W β e ∂ambient d L

def low (p : Parameters) (i : System) (B : Finset (Torus d L)) (F : Spin (Torus d L) → ℝ)
    (W : Noise (Torus d L) → ℝ) (q : ℕ) (y : B → ℝ) (e : Env d L) : ℝ :=
  ∑ β ∈ box B q, tau d ^ (∑ x, β x) * mono β y *
    (wc p i B F W β e * mono β (field p B e))

def shifted (p : Parameters) (i : System) (B : Finset (Torus d L)) (F : Spin (Torus d L) → ℝ)
    (W : Noise (Torus d L) → ℝ) (y : B → ℝ) (e : Env d L) : ℝ :=
  likelihood p B e.1 * W e.1 * value p i B F (move (scaleAt p B y) e)

end PC
open PC

def PCFieldDensityStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (β : B → ℕ) (e : Env d L),
    mono β (field p B e) = mgf p β * PC.density (pinVec p B β) e.1

def PCFieldIntegralStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (G : Env d L → ℝ), regular p B G → Integrable G (ambient d L) → ∀ β : B → ℕ,
    Integrable (fun e => G e * mono β (field p B e)) (ambient d L) ∧
    (∫ e, G e * mono β (field p B e) ∂ambient d L) = mgf p β * ∫ e, G e ∂ambient d L

def PCInvariantStatement : Prop :=
  PCBasicStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (W : Noise (Torus d L) → ℝ),
    incidentWeight B W →
    regular p B (fun e => likelihood p B e.1 * W e.1) ∧
    ∀ (i : System) (F : Spin (Torus d L) → ℝ) (A : Finset (Torus d L)),
      regular p B (fun e => numerator p i B F e A)

def PCRegularStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (W : Noise (Torus d L) → ℝ),
    (∀ z, 0 < likelihood p B z) → regular p B (fun e => likelihood p B e.1 * W e.1) →
    (∀ (i : System) (F : Spin (Torus d L) → ℝ) (A : Finset (Torus d L)),
      regular p B (fun e => numerator p i B F e A)) →
    ∀ (i : System) (F : Spin (Torus d L) → ℝ),
      (∀ k, regular p B (major p i B W k)) ∧ (∀ β, regular p B (wc p i B F W β))

def PCWeightSquareStatement : Prop :=
  PCGridCauchyStatement → PCMomentStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (W : Noise (Torus d L) → ℝ),
    weightOK B W →
    Integrable (fun e => likelihood p B e.1 * W e.1 ^ 2) (ambient d L) ∧
    Real.sqrt (∫ e, likelihood p B e.1 * W e.1 ^ 2 ∂ambient d L) ≤ fourth W

def PCWeightedCSStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X), gridCauchy μ →
    ∀ U W N : X → ℝ, Measurable U → Measurable W → Measurable N → (∀ x, 0 ≤ U x) →
    ∀ k : ℕ, Integrable (fun x => U x * W x ^ 2) μ →
    Integrable (fun x => U x * |N x| ^ (2*k)) μ →
    Integrable (fun x => U x * |W x| * |N x| ^ k) μ ∧
    (∫ x, U x * |W x| * |N x| ^ k ∂μ) ≤ Real.sqrt (∫ x, U x * W x ^ 2 ∂μ) *
      Real.sqrt (∫ x, U x * |N x| ^ (2*k) ∂μ)

def PCWordMomentStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (W : Noise (Torus d L) → ℝ),
    weightOK B W → ∀ (i : System) (k : ℕ), 1 ≤ k → ∀ A, A ⊆ B →
    let h := fun e : Env d L =>
      likelihood p B e.1 * |W e.1| * |numerator p i B (fun _ => 1) e A| ^ k
    Integrable h (ambient d L) ∧
      (∫ e, h e ∂ambient d L) ≤ fourth W * Real.exp (4 * p.t * (k:ℝ)^2 * B.card)

def PCMajorStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (W : Noise (Torus d L) → ℝ),
    weightOK B W → ∀ (i : System) (k : ℕ), 1 ≤ k →
    Integrable (major p i B W k) (ambient d L) ∧
    (∫ e, major p i B W k e ∂ambient d L) ≤ fourth W * sumCost p B.card k

def PCSumMajorStatement : Prop :=
  PCWordMomentStatement → PCMajorStatement

def PCFieldWordStatement : Prop :=
  PCFieldIntegralStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (G : Env d L → ℝ), regular p B G → Integrable G (ambient d L) →
    (∀ e, 0 ≤ G e) → ∀ (k : ℕ) (A : Finset (Torus d L)),
    let h := fun e => G e * (∏ x : B, if x.val ∈ A then field p B e x else 1) ^ k
    Integrable h (ambient d L) ∧ (∫ e, h e ∂ambient d L) ≤
      (∫ e, G e ∂ambient d L) * Real.exp (2 * p.γ * (k:ℝ)^2 * B.card)

def PCCapStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (W : Noise (Torus d L) → ℝ),
    weightOK B W → ∀ (i : System) (k : ℕ), 1 ≤ k →
    let h := fun e => major p i B W k e * capH p B k e
    Integrable h (ambient d L) ∧ (∫ e, h e ∂ambient d L) ≤ fourth W * capCost p B.card k

def PCSumFieldStatement : Prop :=
  PCFieldWordStatement → PCFieldIntegralStatement → PCMajorStatement →
  (∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (W : Noise (Torus d L) → ℝ), weightOK B W → ∀ (i : System) (k : ℕ),
    regular p B (major p i B W k) ∧ ∀ e, 0 ≤ major p i B W k e) → PCCapStatement

def PCCoeffRegularStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ),
    (∀ σ, |F σ| ≤ 1) → weightOK B W → ∀ (i : System) (β : B → ℕ),
    regular p B (wc p i B F W β) ∧ Integrable (wc p i B F W β) (ambient d L)

def PCCoeffDomStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ) (i : System) (β : B → ℕ),
    let k := ∑ x, β x
    (∀ z, 0 < likelihood p B z) → Measurable (wc p i B F W β) →
    Integrable (major p i B W (k+1)) (ambient d L) →
    (∀ e, |coeff p i B F β e| ≤ count B.card k * capN p i B (k+1) e) →
    Integrable (wc p i B F W β) (ambient d L)

def PCLowStatement : Prop :=
  PCCoeffRegularStatement → PCFieldIntegralStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ),
    (∀ σ, |F σ| ≤ 1) → weightOK B W → ∀ (i : System) (q : ℕ) (y : B → ℝ),
    Integrable (low p i B F W q y) (ambient d L) ∧
    (∫ e, low p i B F W q y e ∂ambient d L) = poly p d q (coeffMean p i B F W) y

def PCDominateStatement : Prop :=
  PCExpansionStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ),
    (∀ σ, |F σ| ≤ 1) → (∀ z, 0 < likelihood p B z) →
    ∀ (i : System) (q : ℕ), q ≤ B.card → ∀ y : B → ℝ,
      (∀ x, 1 ≤ y x ∧ y x ≤ (B.card:ℝ)+1) → tau d * ((B.card:ℝ)+1) ≤ 1 →
      ∀ e, |shifted p i B F W y e - low p i B F W q y e| ≤
        (if B.card = 0 then 0 else count B.card q * (tau d * ((B.card:ℝ)+1)) ^ (q+1)) *
        (major p i B W (q+1) e * capH p B (q+1) e)

def PCShiftMeasStatement : Prop :=
  PCBasicStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ), Measurable W →
    ∀ (i : System) (y : B → ℝ), Measurable (shifted p i B F W y)

def PCResidualStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (f g h : X → ℝ) (A M : ℝ),
    Measurable f → Integrable g μ → Integrable h μ → (∫ x, h x ∂μ) ≤ M → 0 ≤ A →
    (∀ x, |f x - g x| ≤ A * h x) →
    Integrable f μ ∧ |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ A * M

def PCIntegratedStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ),
    (∀ σ, |F σ| ≤ 1) → weightOK B W →
    (∀ (i : System) (β : B → ℕ), Integrable (wc p i B F W β) (ambient d L)) ∧
    ∀ (i : System) (q : ℕ), q ≤ B.card → ∀ y : B → ℝ,
      (∀ x, 1 ≤ y x ∧ y x ≤ (B.card:ℝ)+1) → tau d * ((B.card:ℝ)+1) ≤ 1 →
      Integrable (shifted p i B F W y) (ambient d L) ∧
      |gridMean p i B F W y - poly p d q (coeffMean p i B F W) y| ≤
        fourth W * tau d ^ (q+1) * penalty p B.card q

end Parisi
