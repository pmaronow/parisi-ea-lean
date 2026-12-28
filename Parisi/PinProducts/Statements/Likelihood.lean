module
public import Parisi.PinProducts.Statements.Base

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial

def PP.splitTests {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (μ : Measure Y) (U V f : X → ℝ) (W : Y → ℝ) : Prop :=
  ∀ h : ℝ → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
    (∫ x, U x * h (V x) * f x ∂P) = (∫ y, h (W y) ∂μ) * ∫ x, f x ∂P

def PPDensityStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    likelihoodFacts p B → IsProbabilityMeasure (ambient d L) ∧
    let U := fun e : Env d L => likelihood p B e.1
    Measurable U ∧ (∀ e, 0 ≤ U e) ∧ Integrable U (ambient d L)

def PPClippedStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (μ : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (U V : X → ℝ) (W : Y → ℝ),
    Measurable V → Measurable W → Integrable U P → Integrable W μ →
    PP.splitTests P μ U V (fun _ => 1) W →
    ∀ n : ℕ, Integrable (fun x => U x * min |V x| (n + 1 : ℝ)) P ∧
      (∫ x, U x * min |V x| (n + 1 : ℝ) ∂P) ≤ ∫ y, |W y| ∂μ

def PPIncreasingStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (P : Measure X) (U V : X → ℝ) (M : ℝ),
    Measurable U → (∀ x, 0 ≤ U x) → Measurable V →
    (∀ n : ℕ, Integrable (fun x => U x * min |V x| (n + 1 : ℝ)) P ∧
      (∫ x, U x * min |V x| (n + 1 : ℝ) ∂P) ≤ M) →
    Integrable (fun x => U x * V x) P

def PPSignedLimitStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (μ : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (U V f : X → ℝ) (W : Y → ℝ),
    Measurable U → Measurable V → Measurable W → Measurable f → (∀ x, |f x| ≤ 1) →
    Integrable (fun x => U x * V x) P → Integrable W μ → PP.splitTests P μ U V f W →
    Integrable (fun x => U x * V x * f x) P ∧
      (∫ x, U x * V x * f x ∂P) = (∫ y, W y ∂μ) * ∫ x, f x ∂P

def PPLiftStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    likelihoodFacts p B → Measurable (PP.G p i B) →
    ∀ (F : Law (Spin (Torus d L)) → ℝ) (W : Noise (Torus d L) → ℝ),
      Measurable F → (∀ g, |F g| ≤ 1) → incidentWeight B W →
      Integrable W (iid (Features (Torus d L))).toMeasure →
      Integrable (fun e : Env d L => likelihood p B e.1 * W e.1 * F (PP.G p i B e))
        (ambient d L) ∧
      (∫ e, likelihood p B e.1 * W e.1 * F (PP.G p i B e) ∂ambient d L) =
        (∫ z, W z ∂(iid (Features (Torus d L))).toMeasure) *
          ∫ e, F (PP.G p i B e) ∂ambient d L

end Parisi
