module
public import Parisi.Cascade.Defs

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.Cascade

variable {r : ℕ} {T : Type}

def expMinus (s : ℝ≥0∞) : ℝ≥0∞ :=
  if s = ∞ then 0 else ENNReal.ofReal (Real.exp (-s.toReal))

def cloudSum (f : ℝ → ℝ) (e : Cloud) : ℝ≥0∞ :=
  ∑' n, ∑ j ∈ Finset.range (e n).1, ENNReal.ofReal (f ((e n).2 j))

def MarkEnvelope [MeasurableSpace T] (ν : Fin r → Law T) (X : (Fin r → T) → ℝ) : Prop :=
  Measurable X ∧ ∃ (A : ℝ) (g : Fin r → T → ℝ),
    (∀ i, Measurable (g i) ∧ (∀ y, 0 ≤ g i y) ∧
      Integrable (fun y => Real.exp (g i y)) (ν i).toMeasure) ∧
    ∀ y, |X y| ≤ A + ∑ i, g i (y i)

def AtomicGrid (ν : OrderLaw) (q : Fin (r+1) → UnitQ) : Prop :=
  StrictMono q ∧ (∀ i, 0 < ν.toMeasure {q i}) ∧
    ∀ᵐ x ∂ν.toMeasure, x ∈ range q

def levels (ν : OrderLaw) (q : Fin (r+1) → UnitQ) : Fin r → ℝ :=
  fun i => ν.toMeasure.real (Iic (q i.castSucc))

def depthValue (q : Fin (r+1) → UnitQ) (α β : Branches r) : ℝ :=
  (q 0).val + ∑ i : Fin r, if child α i = child β i then
    (q i.succ).val - (q i.castSucc).val else 0

def leafArray (q : Fin (r+1) → UnitQ) (α : ℕ → Branches r) : Arr :=
  fun i j => if i = j then signed 1 else signed (depthValue q (α i) (α j))

def sampled (m : Fin r → ℝ) (q : Fin (r+1) → UnitQ) : Measure Arr :=
  (weightLaw m).toMeasure.bind fun w =>
    (replicas w).toMeasure.map (leafArray q)

def UnitGG (P : Law Arr) : Prop :=
  GramLaw P ∧ (∀ᵐ R ∂P.toMeasure, ∀ i, (R i i).val = 1) ∧ GG P

def BorelGG (P : Law Arr) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (F : Block 1 n → ℝ) (f : Signed → ℝ),
    Measurable F → Measurable f → (∃ A, ∀ x, |F x| ≤ A) → (∃ B, ∀ y, |f y| ≤ B) →
    n * (∫ R, F (block n R) * f (R 0 n) ∂P.toMeasure) =
      (∫ R, F (block n R) ∂P.toMeasure) * (∫ R, f (R 0 1) ∂P.toMeasure) +
        ∑ i ∈ Finset.Ico 1 n, ∫ R, F (block n R) * f (R 0 i) ∂P.toMeasure

def terminal (h : ℝ) : ℝ := Real.log (2 * Real.cosh h)

def finiteLaw (ν : OrderLaw) : Prop :=
  ∃ s : Finset UnitQ, ∀ᵐ x ∂ν.toMeasure, x ∈ s

def GaussianBlocks {C : ℝ} (p : Parameters) (P : Law (Overlaps C))
    (Q : Law (Law ℝ)) : Prop :=
  ∀ n : ℕ, 0 < n →
    (P.toMeasure.bind fun R => (blockNormal p R n).map
      (fun y => fun i : Fin n => y i)) =
    (Q.toMeasure.bind fun ν => Measure.pi fun _ : Fin n => ν.toMeasure)

def coshMean (h : ℝ) (ν : Law ℝ) : ℝ :=
  ∫ y, 2 * Real.cosh (h + y) ∂ν.toMeasure

def weightedLog {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (A : Matrix I I ℝ) : ℝ :=
  ∫ z, Real.log (∑ i, w i * Real.exp (z i)) ∂multivariateGaussian 0 A

def fixedPressure {V : Type} [Fintype V] [DecidableEq V] (p : Parameters) (h : V → ℝ) : ℝ :=
  (∫ z, Real.log (partition fun σ : Spin V =>
     (∑ e : Edge V, Real.sqrt (p.t / Fintype.card V) * z e * edgeSign σ e) +
      ∑ i, h i * sign (σ i)) ∂(iid (Edge V)).toMeasure) / Fintype.card V

end Parisi.Cascade
