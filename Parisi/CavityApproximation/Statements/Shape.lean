module
public import Parisi.CavityApproximation.Statements.Rate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

def caRatioMeanStatement : Prop :=
  ∀ (n : ℕ) (μ : Measure (CaVec n)) (v : ℝ), caExps μ v → ∀ (h : ℝ) (i : Fin n),
    Integrable (fun y => caU h (y i)) μ ∧ (∫ y, caU h (y i) ∂μ) ≤ Real.exp (v/2)

def caMeanUpperStatement : Prop :=
  caAvgIntegralStatement → caRatioMeanStatement →
    ∀ (n : ℕ), 0 < n → ∀ (μ : Measure (CaVec n)) (v : ℝ), caExps μ v → ∀ h,
      Integrable (caM h) μ ∧ (∫ y, caM h y ∂μ) ≤ Real.exp (v/2)

def caLogTangentStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (a : ℝ), (∀ y, 0 < f y) → Integrable f μ →
    Integrable (fun y => Real.log (f y)) μ → (∫ y, f y ∂μ) ≤ Real.exp a →
    (∫ y, Real.log (f y) ∂μ) ≤ a

def caSingleFlipStatement : Prop :=
  ∀ h x : ℝ, 0 < caU h x ∧ (caU h x)⁻¹ ≤ caU h (-x)

def caFlipStatement : Prop :=
  caSingleFlipStatement → caReciprocalStatement → caFactorLogStatement →
    ∀ (n : ℕ), 0 < n → ∀ (h : ℝ) (y : CaVec n),
      2 * terminal h ≤ caF h y + caF h (-y) ∧ caF (-h) y = caF h (-y)

def caReflectIntegralStatement : Prop :=
  ∀ (n : ℕ) (μ : Measure (CaVec n)) [IsProbabilityMeasure μ] (h : ℝ),
    μ.map (fun y => -y) = μ → Integrable (caF h) μ →
    (∀ y : CaVec n, 2 * terminal h ≤ caF h y + caF h (-y) ∧ caF (-h) y = caF h (-y)) →
      terminal h ≤ (∫ y, caF h y ∂μ) ∧ (∫ y, caF (-h) y ∂μ) = ∫ y, caF h y ∂μ

def caFiniteShapeStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → ∀ P : Law (Overlaps C), GramLaw P →
    ∀ (n : ℕ), 0 < n → ∀ h, (terminal h ≤ cavityN p P n h ∧
      cavityN p P n h ≤ terminal h + p.t*C/2) ∧ cavityN p P n (-h) = cavityN p P n h

def caShapeLimitStatement : Prop :=
  ∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (v : ℝ),
    (∀ h, Tendsto (fun n => f n h) atTop (𝓝 (g h))) →
    (∀ n, 0 < n → ∀ h, (terminal h ≤ f n h ∧ f n h ≤ terminal h + v/2) ∧
      f n (-h) = f n h) →
    (∀ h, terminal h ≤ g h ∧ g h ≤ terminal h + v/2) ∧ (∀ h, g (-h) = g h)

def caShapeStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → ∀ P : Law (Overlaps C), GramLaw P →
    (∀ h, terminal h ≤ cavityI p P h ∧ cavityI p P h ≤ terminal h + p.t*C/2) ∧
    (∀ h, cavityI p P (-h) = cavityI p P h)

end Parisi
