module
public import Parisi.PinCoefficients.Statements.Base

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial

namespace PC.Mom

def atom {X : Type} [MeasurableSpace X] (x : X) (G : Law X) : ℝ :=
  G.toMeasure.real {x}

variable {V : Type} [DecidableEq V]

def negSet (B : Finset V) (σ : Spin V) : Finset V :=
  B.filter (fun x => σ x = false)

def flip (A : Finset V) (σ : Spin V) : Spin V :=
  fun x => if x ∈ A then !(σ x) else σ x

def weight [Fintype V] (B : Finset V) (H : Spin V → ℝ) (σ : Spin V) : ℝ :=
  (if negSet B σ = ∅ then Real.exp (H σ) else 0) /
    ∑ ρ, if negSet B ρ = ∅ then Real.exp (H ρ) else 0

variable {d : Dim} {L : Side}

def erase (B : Finset (Torus d L)) (e : Env d L) : Env d L :=
  ((fun c => match c with
    | Sum.inl x => if x ∈ B then 0 else e.1 c
    | Sum.inr _ => e.1 c), e.2)

def removedEnergy (p : Parameters) (i : System) (B : Finset (Torus d L)) :=
  (auxSpin p (torusK d L) (amp d L i B)).hamiltonian

def law (p : Parameters) (i : System) (B : Finset (Torus d L)) :=
  (auxSpin p (torusK d L) (amp d L i B)).conditionPlus B

def deltaVec (p : Parameters) (A : Finset (Torus d L)) (σ : Spin (Torus d L)) :
    Noise (Torus d L) :=
  fun c => match c with
    | Sum.inl _ => 0
    | Sum.inr e => amplitudes p (torusK d L) (.inr e) *
        (edgeSign (flip A σ) e - edgeSign σ e)

def linForm {I : Type} [Fintype I] (a z : I → ℝ) : ℝ := ∑ c, a c * z c

def tilt (n : ℕ) {I : Type} [Fintype I] (a z : I → ℝ) : ℝ :=
  Real.exp ((n : ℝ) * linForm a z)

end PC.Mom

open PC.Mom

def PCMomAtomStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X],
    (∀ x : X, Measurable (atom x) ∧ ∀ G : Law X, 0 ≤ atom x G ∧ atom x G ≤ 1) ∧
    ∀ G : Law X, ∑ x, atom x G = 1

def PCMomBoltzmannStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ),
    0 < partition H ∧
      ∀ σ, atom σ (boltzmann H) = Real.exp (H σ) / partition H

def PCMomConditionStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ)
    (B : Finset V) (G : Law (Spin V)), 0 < partition H →
    (∀ σ, atom σ G = Real.exp (H σ) / partition H) →
    0 < G.toMeasure (pinEvent B) ∧ ∀ σ, atom σ (pinned G B) = weight B H σ

def PCMomEraseStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (e : Env d L), ∃ c : ℝ, ∀ σ, negSet B σ = ∅ →
      removedEnergy p i B e σ = removedEnergy p i B (erase B e) σ + c

def PCMomNormalizeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (B : Finset V) (H Z : Spin V → ℝ),
    (∃ c : ℝ, ∀ σ, negSet B σ = ∅ → H σ = Z σ + c) →
    ∀ σ, weight B H σ = weight B Z σ ∧
      weight B Z σ =
        (∑ ρ, if negSet B ρ = ∅ then
            (if ρ = σ then (1 : ℝ) else 0) * Real.exp (Z ρ) else 0) /
          ∑ ρ, if negSet B ρ = ∅ then Real.exp (Z ρ) else 0

def PCMomMassStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (i : System),
    (∀ σ, Measurable (fun e => atom σ (law p i B e))) ∧
    ∀ e σ, atom σ (law p i B e) = weight B (removedEnergy p i B (erase B e)) σ

def PCMomFlipStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (B A : Finset V), A ⊆ B →
    Function.Involutive (flip A) ∧
    ∀ σ, negSet B (flip A σ) = A ↔ negSet B σ = ∅

def PCMomReindexStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (B A : Finset V)
    (T : Spin V → Spin V) (Z Q F : Spin V → ℝ),
    Function.Involutive T →
    (∀ σ, negSet B (T σ) = A ↔ negSet B σ = ∅) →
    (∀ σ, Z (T σ) = Z σ + Q σ) →
    (∑ σ, if negSet B σ = A then F σ * Real.exp (Z σ) else 0) /
      (∑ σ, if negSet B σ = ∅ then Real.exp (Z σ) else 0) =
        ∑ σ, weight B Z σ * F (T σ) * Real.exp (Q σ)

def PCMomEnergyStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B A : Finset (Torus d L)),
    A ⊆ B → ∀ (i : System) (e : Env d L) (σ : Spin (Torus d L)),
    removedEnergy p i B (erase B e) (flip A σ) =
      removedEnergy p i B (erase B e) σ + linForm (deltaVec p A σ) e.1

def PCMomRepresentationStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B A : Finset (Torus d L)), A ⊆ B →
    ∀ (i : System) (F : Spin (Torus d L) → ℝ) (e : Env d L),
      numerator p i B F e A =
        ∑ σ, atom σ (law p i B e) * F (flip A σ) * Real.exp (linForm (deltaVec p A σ) e.1)

def PCMomSupportStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B A : Finset (Torus d L)), A ⊆ B →
    ∀ (σ : Spin (Torus d L)) c, c ∉ incident B → deltaVec p A σ c = 0

def PCMomSizeStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (A : Finset (Torus d L))
    (σ : Spin (Torus d L)) c, deltaVec p A σ c ^ 2 ≤ 4 * p.t / (2 * (d.val : ℝ))

def PCMomGaussianStatement : Prop :=
  ∀ (I : Type) [Fintype I] (S : Finset I) (a : I → ℝ)
    (t : ℝ) (d : Dim) (b : ℕ), 0 < t →
    S.card ≤ 2 * d.val * b → (∀ c, c ∉ S → a c = 0) →
    (∀ c, a c ^ 2 ≤ 4 * t / (2 * (d.val : ℝ))) →
    (∑ c, a c ^ 2) ≤ 4 * t * b

def PCMomExponentialStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L))
    (a : Noise (Torus d L)) (n : ℕ) (t : ℝ),
    let μ := (iid (Features (Torus d L))).toMeasure
    let v := fun c => (n : ℝ) * a c
    (∀ c, c ∉ incident B → a c = 0) →
    (∑ c, a c ^ 2) ≤ 4 * t * B.card →
    Integrable (fun z => Real.exp (∑ c, v c * z c)) μ →
    (∫ z, Real.exp (∑ c, v c * z c) ∂μ) = Real.exp ((∑ c, v c ^ 2) / 2) →
    incidentWeight B (tilt n a) ∧ Integrable (tilt n a) μ ∧
      (∫ z, tilt n a z ∂μ) ≤ Real.exp (2 * t * (n : ℝ)^2 * B.card)

def PCMomTiltStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B A : Finset (Torus d L)), A ⊆ B →
    ∀ (n : ℕ) (σ : Spin (Torus d L)),
    let μ := (iid (Features (Torus d L))).toMeasure
    let W := tilt n (deltaVec p A σ)
    incidentWeight B W ∧ Integrable W μ ∧
      (∫ z, W z ∂μ) ≤ Real.exp (2 * p.t * (n : ℝ)^2 * B.card)

def PCMomCutStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (U g : Env d L → ℝ),
    let P := ambient d L
    let μ := (iid (Features (Torus d L))).toMeasure
    Integrable U P → Integrable g P → Measurable g → (∀ e, |g e| ≤ 1) →
    (∀ W, incidentWeight B W → (∀ z, |W z| ≤ 1) →
      (∫ e, U e * W e.1 * g e ∂P) = (∫ z, W z ∂μ) * ∫ e, g e ∂P) →
    ∀ W, incidentWeight B W → (∀ z, 0 ≤ W z) → ∀ k : ℕ,
      let f := fun e : Env d L => U e * W e.1 * g e
      IntegrableOn f {e | W e.1 ≤ (k : ℝ)} P ∧
      (∫ e in {e : Env d L | W e.1 ≤ (k : ℝ)}, f e ∂P) =
        (∫ z in {z | W z ≤ (k : ℝ)}, W z ∂μ) * ∫ e, g e ∂P

def PCMomLimitStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (P : Measure X) (μ : Measure Y)
    (r : X → Y) (W : Y → ℝ) (f : X → ℝ) (a : ℝ), Measurable r →
    Measurable W → Integrable W μ → (∀ x, 0 ≤ f x) →
    (∀ k : ℕ, IntegrableOn f {x | W (r x) ≤ (k : ℝ)} P ∧
      (∫ x in {x | W (r x) ≤ (k : ℝ)}, f x ∂P) =
        (∫ y in {y | W y ≤ (k : ℝ)}, W y ∂μ) * a) →
    Integrable f P ∧ (∫ x, f x ∂P) = (∫ y, W y ∂μ) * a

def PCMomTransferStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (F : Law (Spin (Torus d L)) → ℝ),
    let g := fun e => F (law p i B e)
    let μ := (iid (Features (Torus d L))).toMeasure
    Measurable F → (∀ G, 0 ≤ F G ∧ F G ≤ 1) → Measurable g →
    ∀ W, incidentWeight B W → (∀ z, 0 ≤ W z) → Integrable W μ →
    let f := fun e : Env d L => likelihood p B e.1 * W e.1 * g e
    Integrable f (ambient d L) ∧
      (∫ e, f e ∂ambient d L) = (∫ z, W z ∂μ) * ∫ e, g e ∂ambient d L

def PCMomJensenStatement : Prop :=
  ∀ (X : Type) [Fintype X] (m F Q : X → ℝ) (U : ℝ) (n : ℕ),
    (∀ x, 0 ≤ m x) → (∑ x, m x) = 1 → (∀ x, |F x| ≤ 1) → 0 ≤ U → 1 ≤ n →
    U * |∑ x, m x * F x * Real.exp (Q x)| ^ n ≤
      ∑ x, U * Real.exp ((n : ℝ) * Q x) * m x

def PCMomIntegralStatement : Prop :=
  ∀ (X Ω : Type) [Fintype X] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m r : X → Ω → ℝ) (f : Ω → ℝ) (C : ℝ),
    (∀ x, Measurable (m x) ∧ ∀ e, 0 ≤ m x e ∧ m x e ≤ 1) →
    (∀ e, ∑ x, m x e = 1) → Measurable f → (∀ e, 0 ≤ f e) →
    (∀ e, f e ≤ ∑ x, r x e) →
    (∀ x, Integrable (r x) P ∧ (∫ e, r x e ∂P) ≤ C * ∫ e, m x e ∂P) →
    Integrable f P ∧ (∫ e, f e ∂P) ≤ C

end Parisi
