module
public import Parisi.GuerraFinite.Statements.Cuts

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Cascade Contracts

variable {Ω X V : Type} {r : ℕ} [MeasurableSpace Ω]

def GFExpMoments [MeasurableSpace X] (μ : Measure Ω) (H : Ω → X → ℝ) (d : ℝ) : Prop :=
  ∀ (ν : Measure X) [IsProbabilityMeasure ν],
    Integrable (gfExp ν H) μ ∧ Integrable (fun ω => (gfExp ν H ω)⁻¹) μ ∧
    (∫ ω, gfExp ν H ω ∂μ) ≤ Real.exp (d.toNNReal / (2 : ℝ)) ∧
    (∫ ω, (gfExp ν H ω)⁻¹ ∂μ) ≤ Real.exp (d.toNNReal / (2 : ℝ))

def GFControl [MeasurableSpace X] (μ : Measure Ω) (H : Ω → X → ℝ) : Prop :=
  Measurable (Function.uncurry H) ∧ ∃ K : ℝ, ∀ (ν : Measure X) [IsProbabilityMeasure ν],
    Integrable (fun ω => Real.log (gfExp ν H ω)) μ ∧
    (∫ ω, |Real.log (gfExp ν H ω)| ∂μ) ≤ K

def gfField [Fintype V] (h : V → ℝ) (σ : Spin V) : ℝ := ∑ i, h i * sign (σ i)

def gfBase [Fintype V] [DecidableEq V] (h : V → ℝ) : ℝ :=
  Real.log (partition (gfField h))

def gfRef [Fintype V] [DecidableEq V] (h : V → ℝ) (w : Law (Branches r)) :
    Measure (GFState V r) := w.toMeasure.prod (boltzmann (gfField h)).toMeasure

instance gfRefProbability [Fintype V] [DecidableEq V] (h : V → ℝ) (w : Law (Branches r)) :
    IsProbabilityMeasure (gfRef h w) := by
  unfold gfRef
  infer_instance

def gfJoint [Fintype V] [DecidableEq V] (h : V → ℝ) (H : Ω → GFState V r → ℝ)
    (wω : Law (Branches r) × Ω) : ℝ :=
  Real.log (gfExp (gfRef h wω.1) H wω.2)

def gfTotal [Fintype V] [DecidableEq V] (h : V → ℝ) (m : Fin r → ℝ)
    (μ : Measure Ω) (H : Ω → GFState V r → ℝ) : ℝ :=
  ∫ e, gfExpected μ (gfRef h (weights m e)) H ∂(forestLaw m).toMeasure

def gfSection [Fintype V] [DecidableEq V] (h : V → ℝ) (m : Fin r → ℝ)
    (H : Ω × GFMarks V r → GFState V r → ℝ) (a : Ω) : ℝ :=
  ∫ wz, gfJoint h H (wz.1, a, wz.2) ∂markedLaw m (fun _ => iid V)

def GFLogControlStatement : Prop :=
  ∀ (X Ω : Type) [MeasurableSpace X] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : Ω → X → ℝ) (d : ℝ),
    GFHasMarginals μ H d → GFExpMoments μ H d → GFControl μ H

def GFMeasJointStatement : Prop :=
  ∀ (V Ω : Type) [Fintype V] [DecidableEq V] [MeasurableSpace Ω] (r : ℕ) (h : V → ℝ)
    (H : Ω → GFState V r → ℝ), Measurable (Function.uncurry H) →
      Measurable (gfRef (r := r) h) ∧ Measurable (gfJoint h H)

def GFJointIntStatement : Prop :=
  ∀ (V Ω : Type) [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (r : ℕ) (h : V → ℝ) (m : Fin r → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → GFState V r → ℝ),
    GFControl μ H → Measurable (gfJoint h H) →
    Integrable (gfJoint h H) ((weightLaw m).toMeasure.prod μ)

def GFForestStatement : Prop :=
  ∀ (V Ω : Type) [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (r : ℕ) (h : V → ℝ) (m : Fin r → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → GFState V r → ℝ),
    Measurable (weights m) → Measurable (gfJoint h H) →
    Integrable (gfJoint h H) ((weightLaw m).toMeasure.prod μ) →
    Integrable (fun e => gfExpected μ (gfRef h (weights m e)) H) (forestLaw m).toMeasure ∧
    gfTotal h m μ H = ∫ t, gfJoint h H t ∂((weightLaw m).toMeasure.prod μ)

def GFReorderStatement : Prop :=
  ∀ (W Ω T : Type) [MeasurableSpace W] [MeasurableSpace Ω] [MeasurableSpace T]
    (Q : Measure W) (μ : Measure Ω) (ρ : Measure T)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (F : W × Ω × T → ℝ), Integrable F (Q.prod (μ.prod ρ)) →
    (∫ t, F t ∂Q.prod (μ.prod ρ)) = ∫ a, ∫ wz, F (wz.1, a, wz.2) ∂Q.prod ρ ∂μ

def GFJointAverageStatement : Prop :=
  PoissonWeightsStatement →
  ∀ (V Ω : Type) [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (r : ℕ) (h : V → ℝ) (m : Fin r → ℝ), ValidLevels m →
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → GFState V r → ℝ),
    GFControl μ H →
    Integrable (gfJoint h H) ((weightLaw m).toMeasure.prod μ) ∧
    Integrable (fun e => gfExpected μ (gfRef h (weights m e)) H) (forestLaw m).toMeasure ∧
    gfTotal h m μ H = ∫ t, gfJoint h H t ∂((weightLaw m).toMeasure.prod μ)

def GFExchangeStatement : Prop :=
  PoissonWeightsStatement →
  ∀ (V Ω : Type) [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (r : ℕ) (h : V → ℝ) (m : Fin r → ℝ), ValidLevels m →
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω × GFMarks V r → GFState V r → ℝ),
      GFControl (μ.prod (gfNoise V r)) H →
      gfTotal h m (μ.prod (gfNoise V r)) H = ∫ a, gfSection h m H a ∂μ

def GFIntegratedComparisonStatement : Prop :=
  WeightedInterpolationStatement → NormalRealizationStatement → PoissonWeightsStatement →
  ∀ (V Ω T : Type) [Fintype V] [DecidableEq V] [MeasurableSpace Ω] [MeasurableSpace T]
    (r : ℕ) (h : V → ℝ) (m : Fin r → ℝ), ValidLevels m →
  ∀ (μ : Measure Ω) (ρ : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (A : Ω → GFState V r → ℝ) (B : T → GFState V r → ℝ)
    (C E : GFState V r → GFState V r → ℝ) (D : ℝ),
    GFImage μ A C → GFImage ρ B E → GFCutLimit μ A → GFCutLimit ρ B →
    GFControl μ A → GFControl ρ B →
    (∀ x y, E x y ≤ C x y) → (∀ x, C x x - E x x ≤ D) →
    gfTotal h m μ A ≤ gfTotal h m ρ B + D/2

end Parisi
