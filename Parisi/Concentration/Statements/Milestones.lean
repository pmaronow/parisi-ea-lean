module
public import Parisi.Local.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

namespace Parisi
open Local

def concChange {I J : Type} (e : I ≃ J) (x : I → ℝ) (j : J) : ℝ :=
  x (e.symm j)

def concPrepared {n : ℕ} (Q : Law (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ) : Prop :=
  ConvexOn ℝ univ (fun z => V z - sqNorm z / 2) ∧
  Integrable (fun z => Real.exp (-V z)) volume ∧
  0 < (∫ z, Real.exp (-V z)) ∧
  Q.toMeasure = volume.withDensity fun z =>
    ENNReal.ofReal (Real.exp (-V z) / ∫ w, Real.exp (-V w))

def ConcReindexStatement : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℕ) (e : I ≃ Fin n) (P : Law (I → ℝ)), strongLaw 1 P →
    Measurable (concChange e) ∧ Measurable (concChange e.symm) ∧
    ∃ V, concPrepared (P.map (concChange e)) V

def concBounded {X : Type} (f : X → ℝ) : Prop :=
  ∃ B : ℝ, ∀ x, |f x| ≤ B

def concTilt {X : Type} (a : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  Real.exp (a * f x)

def concCenter {X : Type} [MeasurableSpace X] (P : Law X) (f : X → ℝ) (x : X) : ℝ :=
  f x - ∫ y, f y ∂P.toMeasure

def concEntropy {X : Type} [MeasurableSpace X] (P : Law X) (H : X → ℝ) : ℝ :=
  (∫ x, H x * Real.log (H x) ∂P.toMeasure) -
    (∫ x, H x ∂P.toMeasure) * Real.log (∫ x, H x ∂P.toMeasure)

def concMGF {X : Type} [MeasurableSpace X] (P : Law X) (f : X → ℝ) (L : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a →
    Integrable (concTilt a (concCenter P f)) P.toMeasure ∧
    (∫ x, concTilt a (concCenter P f) x ∂P.toMeasure) ≤ Real.exp (a ^ 2 * L ^ 2 / 2)

def ConcEntropyStatement : Prop :=
  ∀ (n : ℕ) (Q : Law (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ), concPrepared Q V →
    ∀ (Z : (Fin n → ℝ) → ℝ) (L : ℝ), 0 < L → lip L Z →
      ContDiff ℝ ∞ Z → concBounded Z → ∀ a : ℝ, 0 < a →
        Integrable (concTilt a Z) Q.toMeasure ∧
        Integrable (fun x => concTilt a Z x * Real.log (concTilt a Z x)) Q.toMeasure ∧
        concEntropy Q (concTilt a Z) ≤
          a ^ 2 * L ^ 2 / 2 * ∫ x, concTilt a Z x ∂Q.toMeasure

def ConcSmoothMGFStatement : Prop :=
  ∀ (n : ℕ) (Q : Law (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ), concPrepared Q V →
    ∀ (Z : (Fin n → ℝ) → ℝ) (L : ℝ), 0 < L → lip L Z →
      ContDiff ℝ ∞ Z → concBounded Z → concMGF Q Z L

def ConcApproximationStatement : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L : ℝ), 0 < L → lip L f →
    ∃ Z : ℕ → (Fin n → ℝ) → ℝ,
      (∀ k, ContDiff ℝ ∞ (Z k) ∧ concBounded (Z k) ∧ lip L (Z k)) ∧
      (∀ k x, |Z k x| ≤ |f x| + 1) ∧
      ∀ x, Tendsto (fun k => Z k x) atTop (𝓝 (f x))

def ConcFinMGFStatement : Prop :=
  ∀ (n : ℕ) (Q : Law (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ), concPrepared Q V →
    ∀ (f : (Fin n → ℝ) → ℝ) (L : ℝ), 0 < L → lip L f →
      Integrable f Q.toMeasure → concMGF Q f L

def concTails {X : Type} [MeasurableSpace X] (P : Law X) (f : X → ℝ) (L : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    P.toMeasure.real {x | t ≤ |concCenter P f x|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * L ^ 2))

def ConcFinTailStatement : Prop :=
  ∀ (n : ℕ) (Q : Law (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ), concPrepared Q V →
    ∀ (f : (Fin n → ℝ) → ℝ) (L : ℝ), 0 < L → lip L f →
      Integrable f Q.toMeasure → concTails Q f L

def ConcZeroStatement : Prop :=
  ∀ (I : Type) [Fintype I] (P : Law (I → ℝ)) (f : (I → ℝ) → ℝ), lip 0 f →
    Integrable f P.toMeasure ∧ ∀ x, concCenter P f x = 0

end Parisi
