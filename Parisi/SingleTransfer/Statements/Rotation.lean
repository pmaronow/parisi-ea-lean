module
public import Parisi.SingleTransfer.Statements.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Spatial Local Contracts Parisi.ST

namespace ST
variable {d : Dim} {L : Side}

abbrev RoPair (d : Dim) (L : Side) := W d L × W d L
abbrev RoIndex (d : Dim) (L : Side) := Col d L ⊕ Col d L

def roLaw (d : Dim) (L : Side) := (μ d L).prod (μ d L)

def roSwap (Z : Finset (Col d L)) (u : ℝ) (x : RoPair d L) : RoPair d L :=
  (rot Z u x.1 x.2, companion Z u x.1 x.2)

def roPack (x : RoPair d L) : RoIndex d L → ℝ := Sum.elim x.1 x.2

def roUnpack (z : RoIndex d L → ℝ) : RoPair d L :=
  (fun i => z (.inl i), fun i => z (.inr i))

def roUnit {I : Type} [DecidableEq I] (i j : I) : ℝ := if j = i then 1 else 0

def roRow (Z : Finset (Col d L)) (u : ℝ) (k j : RoIndex d L) : ℝ :=
  match k with
  | .inl i => if i ∈ Z then Real.cos u * roUnit (.inl i) j + Real.sin u * roUnit (.inr i) j
              else roUnit (.inl i) j
  | .inr i => if i ∈ Z then Real.sin u * roUnit (.inl i) j - Real.cos u * roUnit (.inr i) j
              else roUnit (.inr i) j

def roCoeff (p : Parameters) (Z : Finset (Col d L)) (σ : X d L) : W d L :=
  fun i => if i ∈ Z then -(amplitudes p (torusK d L) i * feature σ i) else 0

def roProb (P : X d L → ℝ) : Prop := (∀ σ, 0 < P σ) ∧ ∑ σ, P σ = 1

def roKernel (P : Obs d L) : Prop :=
  (∀ σ, Measurable fun w => P w σ) ∧ ∀ w, roProb (P w)

def roWeight (p : Parameters) (s : ℝ) (τ : Tree d L) : Obs d L :=
  fun w => wt p s (w, τ)

def roMean (P g : X d L → ℝ) : ℝ := ∑ σ, P σ * g σ

def roCov (P g v : X d L → ℝ) : ℝ :=
  roMean P (fun σ => g σ * v σ) - roMean P g * roMean P v

def roForm (a : X d L → W d L) (y : W d L) : X d L → ℝ := fun σ => lin (a σ) y

def roValue (Z : Finset (Col d L)) (P f : Obs d L) (u : ℝ) (x : RoPair d L) : ℝ :=
  roMean (P (roSwap Z u x).1) (f x.1)

def roDer (Z : Finset (Col d L)) (P f : Obs d L) (a : X d L → W d L)
    (u : ℝ) (x : RoPair d L) : ℝ :=
  roCov (P (roSwap Z u x).1) (f x.1) (roForm a (roSwap Z u x).2)

def roSecond (P : Obs d L) (a : X d L → W d L) (x : RoPair d L) : ℝ :=
  roMean (P x.1) fun σ => (roForm a x.2 σ)^2

def roAvg (Z : Finset (Col d L)) (P f : Obs d L) (u : ℝ) : ℝ :=
  ∫ x, roValue Z P f u x ∂roLaw d L

def roFixed (P f : Obs d L) : ℝ := ∫ w, roMean (P w) (f w) ∂μ d L

end ST

def StRoPackStatement : Prop :=
  ∀ (d : Dim) (L : Side),
    MeasurePreserving roPack (roLaw d L) (iid (RoIndex d L)).toMeasure ∧
    MeasurePreserving roUnpack (iid (RoIndex d L)).toMeasure (roLaw d L)

def StRoOrthStatement : Prop :=
  GaussianStatement → ∀ (I : Type) [Fintype I] [DecidableEq I] (A : I → I → ℝ),
    (∀ i j, lin (A i) (A j) = roUnit i j) →
    MeasurePreserving (fun z i => lin (A i) z) (iid I).toMeasure (iid I).toMeasure

def StRoGramStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (u : ℝ) (i j : RoIndex d L),
    lin (roRow Z u i) (roRow Z u j) = roUnit i j

def StRoActionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (u : ℝ),
    roUnpack ∘ (fun z i => lin (roRow Z u i) z) ∘ roPack = roSwap Z u

def StRoMoveStatement : Prop :=
  ∀ {d : Dim} {L : Side} (T : RoPair d L → RoPair d L),
    MeasurePreserving T (roLaw d L) (roLaw d L) →
    ∀ g : RoPair d L → ℝ, Integrable g (roLaw d L) →
      Integrable (g ∘ T) (roLaw d L) ∧ (∫ x, g (T x) ∂roLaw d L) = ∫ x, g x ∂roLaw d L

def StRoNormStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (Z : Finset (Col d L)) (σ : X d L),
    sqNorm (roCoeff p Z σ) ≤ max p.t p.γ * Z.card

def StRoEnergyStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (Z : Finset (Col d L)) (s : ℝ) (τ : Tree d L)
      (σ : X d L) (x : RoPair d L) (u : ℝ),
    HasDerivAt (fun r => (auxSpin p (torusK d L) (fun _ => s)).hamiltonian
      ((roSwap Z r x).1, τ) σ) (roForm (roCoeff p Z) (roSwap Z u x).2 σ) u

def StRoQuotientStatement : Prop :=
  ∀ {d : Dim} {L : Side} (H : ℝ → X d L → ℝ) (g v : X d L → ℝ) (u : ℝ),
    (∀ σ, HasDerivAt (fun r => H r σ) (v σ) u) →
    let P := fun r σ => Real.exp (H r σ) / partition (H r)
    HasDerivAt (fun r => roMean (P r) g) (roCov (P u) g v) u

def StRoBoundStatement : Prop :=
  ∀ {d : Dim} {L : Side} (P g v : X d L → ℝ) (B : ℝ), roProb P → (∀ σ, |g σ| ≤ B) →
    |roCov P g v| ≤ 2 * B * ∑ σ, |v σ|

def StRoSquareStatement : Prop :=
  ∀ {d : Dim} {L : Side} (P g v : X d L → ℝ) (B : ℝ), roProb P → (∀ σ, g σ ^ 2 ≤ B ^ 2) →
    ∀ q : ℝ, 0 ≤ roMean P (fun σ => v σ ^ 2) * (q * q) + (2 * roCov P g v) * q + B ^ 2

def StRoTrigStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (a : W d L),
    (∀ i, i ∉ Z → a i = 0) → ∀ (x : RoPair d L) (u : ℝ),
      |lin a (roSwap Z u x).2| ≤ |lin a x.1| + |lin a x.2|

def StRoMajorantStatement : Prop :=
  ∀ {d : Dim} {L : Side} (a : X d L → W d L), (∀ σ, Integrable (lin (a σ)) (μ d L)) →
    Integrable (fun x : RoPair d L => ∑ σ, (|lin (a σ) x.1| + |lin (a σ) x.2|)) (roLaw d L)

def StRoMeasStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (P f : Obs d L) (a : X d L → W d L),
    roKernel P → Measurable (Function.uncurry f) → Bdd f → ∀ u : ℝ,
    Integrable (roValue Z P f u) (roLaw d L) ∧ Measurable (roDer Z P f a u)

def StRoMomentStatement : Prop :=
  ∀ {d : Dim} {L : Side} (P : Obs d L) (a : X d L → W d L) (K : ℝ), roKernel P →
    (∀ σ, Integrable (fun y => lin (a σ) y ^ 2) (μ d L)) →
    (∀ σ, (∫ y, lin (a σ) y ^ 2 ∂μ d L) ≤ K) →
    Integrable (roSecond P a) (roLaw d L) ∧ (∫ x, roSecond P a x ∂roLaw d L) ≤ K

def StRoIntegrateStatement : Prop :=
  ∀ {d : Dim} {L : Side} (D V U : RoPair d L → ℝ),
    Integrable D (roLaw d L) → Integrable V (roLaw d L) → Integrable U (roLaw d L) →
    (∀ x q, 0 ≤ V x * (q * q) + (2 * D x) * q + U x) →
    ∀ q, 0 ≤ (∫ x, V x ∂roLaw d L) * (q * q) +
      (2 * ∫ x, D x ∂roLaw d L) * q + ∫ x, U x ∂roLaw d L

def StRoDiscStatement : Prop :=
  ∀ (D V K n M : ℝ), 0 ≤ K → 0 ≤ n → 0 ≤ M → V ≤ K * n →
    (∀ q, 0 ≤ V * (q * q) + (2 * D) * q + M ^ 2) →
    |D| ≤ Real.sqrt K * Real.sqrt n * M

def StRoSmoothStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (u : ℝ) (f : Obs d L),
    Measurable (Function.uncurry f) → Bdd f →
    (∀ σ, Measurable fun w => stSmooth Z u f w σ) ∧ Bdd (stSmooth Z u f)

def StRoFubiniStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (u : ℝ) (P f : Obs d L),
    roKernel P → Measurable (Function.uncurry f) → Bdd f →
    roFixed P (stSmooth Z u f) =
      ∫ x : RoPair d L, roMean (P x.1) (f (roSwap Z u x).1) ∂roLaw d L

def StRoFlipStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (u : ℝ) (P f : Obs d L) (x : RoPair d L),
    roValue Z P f u (roSwap Z u x) = roMean (P x.1) (f (roSwap Z u x).1)

def StRoZeroStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (P f : Obs d L),
    roKernel P → Measurable (Function.uncurry f) → Bdd f → roAvg Z P f 0 = roFixed P f

def StRoTreeStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (s : ℝ) (f : Obs d L),
    (∀ σ, Measurable (fun e : Env d L => wt p s e σ)) →
    (∀ e : Env d L, roProb (wt p s e)) → (∀ σ, Measurable fun w => f w σ) → Bdd f →
    Integrable (fun τ => roFixed (roWeight p s τ) f) (treeLaw d L) ∧
    avg p s f = ∫ τ, roFixed (roWeight p s τ) f ∂treeLaw d L

def StRoDerivativeStatement : Prop :=
  GaussianStatement → ∀ (p : Parameters) {d : Dim} {L : Side} (Z : Finset (Col d L)) (s : ℝ)
    (τ : Tree d L) (f : Obs d L), roKernel (roWeight p s τ) →
    Measurable (Function.uncurry f) → Bdd f → ∀ u : ℝ,
    let P := roWeight p s τ
    let D := roDer Z P f (roCoeff p Z) u
    Integrable D (roLaw d L) ∧ HasDerivAt (roAvg Z P f) (∫ x, D x ∂roLaw d L) u

def StRoVelocityStatement : Prop :=
  GaussianStatement → ∀ (p : Parameters) {d : Dim} {L : Side} (Z : Finset (Col d L))
    (P : Obs d L), roKernel P → ∀ u : ℝ,
    let V := roSecond P (roCoeff p Z) ∘ roSwap Z u
    Integrable V (roLaw d L) ∧ (∫ x, V x ∂roLaw d L) ≤ max p.t p.γ * Z.card

def StRoRateStatement : Prop :=
  GaussianStatement → ∀ (p : Parameters) {d : Dim} {L : Side} (Z : Finset (Col d L)) (s : ℝ)
    (τ : Tree d L) (f : Obs d L), roKernel (roWeight p s τ) →
    Measurable (Function.uncurry f) → Bdd f → ∀ u : ℝ,
    ∃ D : ℝ, HasDerivAt (roAvg Z (roWeight p s τ) f) D u ∧
      |D| ≤ Real.sqrt (max p.t p.γ) * Real.sqrt Z.card * rmsF f

def StRoExchangeStatement : Prop :=
  GaussianStatement → ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) (u : ℝ) (P f : Obs d L),
    roKernel P → Measurable (Function.uncurry f) → Bdd f →
    roFixed P (stSmooth Z u f) = roAvg Z P f u

def StRoFixedStatement : Prop :=
  GaussianStatement → ∀ (p : Parameters) {d : Dim} {L : Side} (Z : Finset (Col d L)) (θ s : ℝ)
    (τ : Tree d L) (f : Obs d L), 0 ≤ θ → roKernel (roWeight p s τ) →
    Measurable (Function.uncurry f) → Bdd f →
    |roFixed (roWeight p s τ) (stSmooth Z θ f) - roFixed (roWeight p s τ) f| ≤
      Real.sqrt (max p.t p.γ) * θ * Real.sqrt Z.card * rmsF f

end Parisi
