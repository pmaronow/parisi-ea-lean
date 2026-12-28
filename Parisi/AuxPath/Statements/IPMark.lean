module
public import Parisi.AuxPath.Statements.IPIndex

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory OAI.IsingPerceptron
open scoped ENNReal
namespace Parisi
open Spatial

namespace AuxPath.IP

variable {d : Dim} {L : Side}

def continuation (H : Energy d L) (s : ℝ) (i : ℕ) :=
  backward H s (depth d - i)

def updateField (d : Dim) (L : Side) (s : ℝ) (i : ℕ) (p : Vec d L × Vec d L) : Vec d L :=
  if i < depth d then fun a => p.1 a + s * Real.sqrt (delta d) * p.2 a else p.1

def mult (H : Energy d L) (s : ℝ) (i : ℕ) (p : Vec d L × Vec d L) : ℝ :=
  Real.exp (continuation H s (i+1) (updateField d L s i p) - continuation H s i p.1)

def normalizedMult (H : Energy d L) (s : ℝ) : Prop :=
  (∀ i, Measurable (mult H s i)) ∧ (∀ i, Measurable (updateField d L s i)) ∧
  (∀ i x y, 0 < mult H s i (x,y)) ∧
  ∀ i x, (∫⁻ y, ENNReal.ofReal (mult H s i (x,y) ^ ipExponent d i) ∂(iid (Torus d L)).toMeasure) = 1

def densityFactor (H : Energy d L) (s : ℝ) (z : Spatial.Path d L) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-continuation H s 0 0) * base H s z)

def leftWeight (H : Energy d L) (s : ℝ) (p : Coord d L) (v : LabeledLeaf (depth d)) : ℝ≥0∞ :=
  labeledWeight (depth d) (mult H s) (updateField d L s) 0 (p,v)

def rightWeight (H : Energy d L) (s : ℝ) (_ : NoiseEnv d L) (v : NoisePath d L) : ℝ≥0∞ :=
  noiseLeafProduct (depth d) (mult H s) (updateField d L s) 0 v

def retained {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A] [Nonempty A]
    (P : Measure Ω) (k : Ω → Measure A) (z : Ω → A → Spatial.Path d L)
    (w : Ω → A → ℝ≥0∞) (H : Energy d L) (s : ℝ) (F : TestFn d L) : ℝ :=
  ∫ p, (∫ a, terminalTest H s F (z p a) ∂normalizeMass ((k p).withDensity (w p))) ∂P

end AuxPath.IP
open AuxPath.IP

def auxPathIPMultStatement : Prop :=
  smoothInput → ∀ (d : Dim) (L : Side) (H : Energy d L) (s : ℝ),
    CascadeExponents (depth d) (ipExponent d) → normalizedMult H s

def auxPathIPTerminalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Energy d L) (s : ℝ) (n i : ℕ), i+n = depth d →
    ∀ (x : Vec d L) (v : NoiseLeaf (Vec d L) n),
      noiseLeafTerminal n (fun j => continuation H s (i+j)) (fun j => updateField d L s (i+j)) x v =
        backward H s 0 (fun a => x a + s * Real.sqrt (delta d) * ∑ j, noiseLeafMark n v j a)

def auxPathIPFactorStatement : Prop :=
  auxPathIPTerminalStatement →
  ∀ (d : Dim) (L : Side) (H : Energy d L) (s : ℝ),
    (∀ p v, leftWeight H s p v = densityFactor H s (coordZ p v)) ∧
    (∀ p v, rightWeight H s p v = densityFactor H s (noiseZ p v))

def auxPathIPProjectStatement : Prop :=
  ∀ (Ω A Δ B : Type) [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Δ]
      [MeasurableSpace B] (P : Measure Ω) (Q : Measure Δ)
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (k : Ω → Measure A) (l : Δ → Measure B)
      [∀ p, IsProbabilityMeasure (k p)] [∀ q, IsProbabilityMeasure (l q)]
      (hk : Measurable k) (hl : Measurable l) (f : Ω → A → B),
    Measurable (Function.uncurry f) →
    (P ⊗ₘ probabilityReplicaKernel k hk).map (fun p i => f p.1 (p.2 i)) =
      probabilityReplicaKernel l hl ∘ₘ Q →
    ∀ g : B → ℝ, Measurable g → (∀ b, |g b| ≤ 1) →
      (∫ p, (∫ a, g (f p a) ∂k p) ∂P) = ∫ q, (∫ b, g b ∂l q) ∂Q

def auxPathIPDonorMarkStatement : Prop :=
  auxPathIPProjectStatement → auxPathIPTestStatement →
  ∀ (d : Dim) (L : Side) (H : Energy d L) (s : ℝ) (F : TestFn d L),
    unitTest F → CascadeExponents (depth d) (ipExponent d) → normalizedMult H s →
    retained (coordLaw d L) coordK coordZ (leftWeight H s) H s F =
      retained (noiseLaw d L) noiseK noiseZ (rightWeight H s) H s F

def auxPathIPQuotientStatement : Prop :=
  auxPathIPTestStatement →
  ∀ (d : Dim) (L : Side) (A : Type) [MeasurableSpace A] [Nonempty A]
      (μ : Measure A) [IsProbabilityMeasure μ] (z : A → Spatial.Path d L),
    Measurable z → ∀ (H : Energy d L) (s : ℝ) (F : TestFn d L), unitTest F →
    Integrable (fun a => base H s (z a)) μ → 0 < (∫ a, base H s (z a) ∂μ) →
      (∫ a, terminalTest H s F (z a) ∂normalizeMass (μ.withDensity (fun a =>
        densityFactor H s (z a)))) =
      (∫ a, signedSum H s F (z a) ∂μ) / (∫ a, base H s (z a) ∂μ)

def auxPathIPRetainedStatement : Prop :=
  auxPathIPQuotientStatement → auxPathIPTestStatement →
  ∀ (d : Dim) (L : Side) (Ω A : Type) [MeasurableSpace Ω] [MeasurableSpace A] [Nonempty A]
      (P : Measure Ω) (k : Ω → Measure A) (z : Ω → A → Spatial.Path d L)
      (w : Ω → A → ℝ≥0∞) (H : Energy d L) (s : ℝ) (F : TestFn d L),
    matched P k z → unitTest F → regular P k z H s →
    (∀ p a, w p a = densityFactor H s (z p a)) →
    retained P k z w H s F = ∫ p, response k z H s F p ∂P

end Parisi
