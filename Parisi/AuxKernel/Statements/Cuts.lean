module
public import Parisi.AuxKernel.Statements.Fields

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

def akBox (r n : ℕ) : Set (Branches r) := {α | ∀ i, α i < n}

def akCut {r : ℕ} (w : Law (Branches r)) (n : ℕ) : Law (Branches r) :=
  if h : w.toMeasure (akBox r n) = 0 then diracProba (fun _ => 0)
  else ⟨ProbabilityTheory.cond w.toMeasure (akBox r n), cond_isProbabilityMeasure h⟩

def AKBoxesStatement : Prop :=
  ∀ r, Monotone (akBox r) ∧ (⋃ n, akBox r n) = univ ∧
    ∀ n, (akBox r n).Finite

def AKCutMeasStatement : Prop :=
  ∀ r n, Measurable fun w : Law (Branches r) => akCut w n

def AKCutSupportStatement : Prop :=
  ∀ (r n : ℕ) (w : Law (Branches r)), ∀ᵐ α ∂(akCut w n).toMeasure,
    α ∈ insert (fun _ => 0) (akBox r n)

def AKCutMassStatement : Prop :=
  ∀ (r : ℕ) (w : Law (Branches r)), Monotone (akBox r) → (⋃ n, akBox r n) = univ →
    Tendsto (fun n => w.toMeasure.real (akBox r n)) atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, w.toMeasure (akBox r n) ≠ 0

def AKCutIntegralStatement : Prop :=
  ∀ (r : ℕ) (w : Law (Branches r)), Monotone (akBox r) → (⋃ n, akBox r n) = univ →
    Tendsto (fun n => w.toMeasure.real (akBox r n)) atTop (𝓝 1) →
    (∀ᶠ n in atTop, w.toMeasure (akBox r n) ≠ 0) →
    ∀ f : Branches r → ℝ, Integrable f w.toMeasure →
      Tendsto (fun n => ∫ α, f α ∂(akCut w n).toMeasure) atTop (𝓝 (∫ α, f α ∂w.toMeasure))

def AKCutLawStatement : Prop :=
  ∀ (r : ℕ) (w : Law (Branches r)),
    Tendsto (fun n => w.toMeasure.real (akBox r n)) atTop (𝓝 1) ∧
    (∀ n, Measurable (fun v : Law (Branches r) => akCut v n) ∧
      ∃ s : Set (Branches r), s.Finite ∧ ∀ᵐ α ∂(akCut w n).toMeasure, α ∈ s) ∧
    ∀ f : Branches r → ℝ, Integrable f w.toMeasure →
      Tendsto (fun n => ∫ α, f α ∂(akCut w n).toMeasure) atTop (𝓝 (∫ α, f α ∂w.toMeasure))

open scoped Classical in
def AKAtomLimitStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (B : Finset V)
    (H : Spin V → ℝ) (J : ℕ → Spin V → ℝ),
    (∀ σ, Tendsto (fun n => J n σ) atTop (𝓝 (H σ))) →
    (∀ A : Spin V → ℝ, ∀ σ : Spin V,
      (pinned (boltzmann A) B).toMeasure.real {σ} =
      (if σ ∈ pinEvent B then Real.exp (A σ) else 0) /
        (∑ s, if s ∈ pinEvent B then Real.exp (A s) else 0)) →
    ∀ σ, Tendsto (fun n => (pinned (boltzmann (J n)) B).toMeasure.real {σ})
      atTop (𝓝 ((pinned (boltzmann H) B).toMeasure.real {σ}))

def AKCutSpinStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L) (a : Vec d L)
    (B : Finset (Torus d L)) (ω : Env d L), AKLeafGood a ω.2 →
    ∀ σ, Tendsto (fun n =>
      ((auxSpin p K a).conditionPlus B (ω.1, akCut ω.2.1 n, ω.2.2)).toMeasure.real {σ})
      atTop (𝓝 (((auxSpin p K a).conditionPlus B ω).toMeasure.real {σ}))

def AKFixedGoodStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L) (w : Law (Leaves d)),
    ∀ᵐ z ∂(akMarksLaw d L).toMeasure, AKLeafGood a (w,z)

def AKScaleIdentityStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a y : Vec d L) (t : ℝ) (σ : Spin (Torus d L)),
    twist (fun x => t * a x) y σ = t * twist a y σ

def AKExpWindowStatement : Prop :=
  ∀ (s t u y C : ℝ), |s - t| ≤ 1 → |y| ≤ C →
    let b := (Real.exp ((t+2)*u) + Real.exp ((t-2)*u)) * C
    |Real.exp (s*u) * y| ≤ b ∧ |Real.exp (s*u) * u * y| ≤ b

def AKApplyWindowStatement : Prop :=
  (∀ (s t u y C : ℝ), |s - t| ≤ 1 → |y| ≤ C →
    let b := (Real.exp ((t+2)*u) + Real.exp ((t-2)*u)) * C
    |Real.exp (s*u) * y| ≤ b ∧ |Real.exp (s*u) * u * y| ≤ b) →
  ∀ (X : Type) [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] (w : Law X)
    (T F : X → ℝ) (C t : ℝ), 0 ≤ C → (∀ x, |F x| ≤ C) →
    Integrable (fun x => Real.exp ((t+2) * T x)) w.toMeasure →
    Integrable (fun x => Real.exp ((t-2) * T x)) w.toMeasure →
    Integrable (fun x => Real.exp (t * T x) * F x) w.toMeasure ∧
    Integrable (fun x => Real.exp (t * T x) * T x * F x) w.toMeasure ∧
    HasDerivAt (fun s => ∫ x, Real.exp (s * T x) * F x ∂w.toMeasure)
      (∫ x, Real.exp (t * T x) * T x * F x ∂w.toMeasure) t

def AKScaleDerivStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L) (w : Law (Leaves d)) (t : ℝ),
    ∀ᵐ z ∂(akMarksLaw d L).toMeasure, ∀ (σ : Spin (Torus d L)) (F : Leaves d → ℝ)
      (C : ℝ), 0 ≤ C → (∀ α, |F α| ≤ C) →
      let T := fun α => twist a (leafField (w,z) α) σ
      Integrable (fun α => Real.exp (t * T α) * F α) w.toMeasure ∧
      Integrable (fun α => Real.exp (t * T α) * T α * F α) w.toMeasure ∧
      HasDerivAt (fun s => ∫ α, Real.exp (s * T α) * F α ∂w.toMeasure)
        (∫ α, Real.exp (t * T α) * T α * F α ∂w.toMeasure) t

end Parisi
