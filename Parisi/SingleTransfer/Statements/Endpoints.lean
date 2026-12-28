module
public import Parisi.SingleTransfer.Statements.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Spatial Parisi.ST

namespace ST
variable {d : Dim} {L : Side}

def firstSpin (F : DisorderTest d L) : Obs d L :=
  fun w σ => F w (fun _ => σ)

def stScale : System → ℝ
  | .original => 0
  | .auxiliary => 1

def atomId (p : Parameters) (d : Dim) (L : Side) (s : ℝ) : Prop :=
  ∀ (e : Env d L) (σ : X d L),
    ((auxSpin p (torusK d L) (fun _ => s)).conditionPlus ∅ e).toMeasure.real {σ} =
      wt p s e σ

def weightMeas (p : Parameters) (d : Dim) (L : Side) (s : ℝ) : Prop :=
  ∀ σ, Measurable (fun e : Env d L => wt p s e σ)

def Identifies (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ f : Obs d L, Measurable (Function.uncurry f) → Bdd f →
    pathMean p s (liftObs f) = avg p s f

def Marginal (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : W d L → ℝ, Measurable u → (∃ B : ℝ, ∀ w, |u w| ≤ B) →
    pathMean p s (fun z _ => u (noisePart z)) = ∫ w, u w ∂μ d L

end ST

def StAtomStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (s : ℝ), atomId p d L s

def StAtomMeasStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (s : ℝ),
    auxFacts p d L → atomId p d L s → weightMeas p d L s

def StFirstLawStatement : Prop :=
  ∀ {d : Dim} {L : Side} (G : Law (X d L)) (U : Test d L), First 1 U →
    (∫ σ, U σ ∂(replicas G).toMeasure) =
      ∑ τ, G.toMeasure.real {τ} * U (fun _ => τ)

def StSampleEvalStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (i : System) (F : DisorderTest d L),
    (∀ w, First 1 (F w)) → Measurable (Function.uncurry F) →
      Integrable (fun w => Spatial.envelope 1 F w ^ 2) (μ d L) →
      samples p i ∅ ∅ F = avg p (stScale i) (firstSpin F)

def StFirstDataStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (F : DisorderTest d L),
    Measurable (Function.uncurry F) → (∀ z, First 1 (F z)) → ByNoise Z F →
    Measurable (Function.uncurry (firstSpin F)) ∧ Uses Z (firstSpin F) ∧
    Spatial.envelope 1 F = mx (firstSpin F)

def StLeafSpinStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side}, auxFacts p d L →
    ∀ (s : ℝ) (f : Obs d L), Measurable (Function.uncurry f) → Bdd f →
      leafMean p s (fun w _ => f w) = avg p s f

def StAvgNoiseStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (s : ℝ) (u : W d L → ℝ),
    Measurable u → (∃ B : ℝ, ∀ w, |u w| ≤ B) → (∀ e : Env d L, ∑ σ, wt p s e σ = 1) →
      avg p s (fun w _ => u w) = ∫ w, u w ∂μ d L

def StIdentifyStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L → pathFacts p d L →
    Identifies p d L

def StMarginalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), Identifies p d L → Marginal p d L

def StWeightMeasStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L → ∀ s, weightMeas p d L s

end Parisi
