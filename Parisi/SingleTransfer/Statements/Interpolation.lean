module
public import Parisi.SingleTransfer.Statements.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Parisi
open Spatial Parisi.ST

namespace ST.Ip

abbrev Label (d : Dim) (L : Side) := Leaves d × X d L
abbrev Data (d : Dim) (L : Side) := W d L × Path d L × X d L

variable {d : Dim} {L : Side}

def base (e : Env d L) : Measure (Label d L) := e.2.1.toMeasure.prod Measure.count

def readData (e : Env d L) (q : Label d L) : Data d L :=
  (e.1, Cascade.pathMarks q.1 e.2.2, q.2)

def readPath (F : Data d L → ℝ) : Joint d L :=
  fun z σ => F (noisePart z, pathPart z, σ)

def obs (f : Obs d L) (x : Data d L) : ℝ := f x.1 x.2.2

def terminal (d : Dim) (L : Side) (x : Data d L) : ℝ :=
  twist (fun _ => 1) (pathAt x.2.1 (depth d)) x.2.2

def baseEnergy (p : Parameters) (e : Env d L) (q : Label d L) : ℝ :=
  profileEnergy p (torusK d L) e.1 q.2

def leafScore (e : Env d L) : Label d L → ℝ := terminal d L ∘ readData e

def stGibbs (p : Parameters) (s : ℝ) (e : Env d L) : Measure (Label d L) :=
  (base e).tilted fun q => baseEnergy p e q + s * leafScore e q

def thermal (p : Parameters) (F : Data d L → ℝ) (s : ℝ) (e : Env d L) : ℝ :=
  ∫ q, F (readData e q) ∂stGibbs p s e

def cov (p : Parameters) (f : Obs d L) (s : ℝ) (e : Env d L) : ℝ :=
  thermal p (fun x => obs f x * terminal d L x) s e -
    thermal p (obs f) s e * thermal p (terminal d L) s e

def bounded {Ω : Type} (f : Ω → ℝ) : Prop := ∃ C : ℝ, ∀ x, |f x| ≤ C

def cap (F : Data d L → ℝ) (m : ℝ) (n : ℕ) (x : Data d L) : ℝ :=
  min ((F x - m)^2) n

variable {Ω : Type}

def weight (H T : Ω → ℝ) (s : ℝ) (x : Ω) : ℝ := Real.exp (H x + s * T x)

variable [MeasurableSpace Ω]

def expEnds (ν : Measure Ω) (H T : Ω → ℝ) : Prop :=
  ν ≠ 0 ∧ Measurable H ∧ Measurable T ∧
    Integrable (weight H T 2) ν ∧ Integrable (weight H T (-2)) ν

def dominated (ν : Measure Ω) (H T : Ω → ℝ) : Prop :=
  ∃ g : Ω → ℝ, Integrable g ν ∧ ∀ u : ℝ, |u| ≤ 3/2 → ∀ x,
    weight H T u x ≤ g x ∧ |T x| * weight H T u x ≤ g x ∧
    (T x)^2 * weight H T u x ≤ g x

def rawDeriv (ν : Measure Ω) (H T F : Ω → ℝ) (s : ℝ) : Prop :=
  Integrable (fun x => weight H T s x * F x) ν ∧
  Integrable (fun x => weight H T s x * (F x * T x)) ν ∧
  HasDerivAt (fun u => ∫ x, weight H T u x * F x ∂ν)
    (∫ x, weight H T s x * (F x * T x) ∂ν) s

def regularAt (p : Parameters) (s : ℝ) (e : Env d L) : Prop :=
  Integrable (weight (baseEnergy p e) (leafScore e) s) (base e) ∧
  IsProbabilityMeasure (stGibbs p s e) ∧ MemLp (leafScore e) 2 (stGibbs p s e)

def boundedTransfer (p : Parameters) (d : Dim) (L : Side) (s : ℝ) : Prop :=
  (∀ σ : X d L, Integrable (fun z => Real.exp (pathLog p s z σ)) (iid (Inputs d L)).toMeasure) ∧
  ∀ F : Data d L → ℝ, Measurable F → bounded F →
    Integrable (thermal p F s) (ambient d L) ∧
    (∫ e, thermal p F s e ∂ambient d L) = pathMean p s (readPath F)

def moment (p : Parameters) (s : ℝ) (F : Data d L → ℝ) (m A : ℝ) : Prop :=
  let U := thermal p (fun x => (F x - m)^2) s
  Integrable U (ambient d L) ∧ (∫ e, U e ∂ambient d L) ≤ A

def unitTime : Measure ℝ := volume.restrict (Ioc 0 1)

end ST.Ip
open Parisi.ST.Ip

def StIpReferenceStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side}, auxFacts p d L →
    IsProbabilityMeasure (ambient d L) ∧
    ∀ᵐ e ∂ambient d L, expEnds (base e) (baseEnergy p e) (leafScore e)

def StIpEnvelopeStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (H T : Ω → ℝ),
    expEnds ν H T → dominated ν H T

def StIpNormalizeStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (H T : Ω → ℝ),
    expEnds ν H T → dominated ν H T → ∀ s ∈ Icc (0 : ℝ) 1,
    let G := ν.tilted (fun x => H x + s * T x)
    Integrable (weight H T s) ν ∧ IsProbabilityMeasure G ∧ MemLp T 2 G

def StIpDifferentiateStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (H T : Ω → ℝ),
    expEnds ν H T → dominated ν H T → ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ F : Ω → ℝ, Measurable F → bounded F → rawDeriv ν H T F s

def StIpQuotientStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (H T F : Ω → ℝ) (s : ℝ),
    ν ≠ 0 → Integrable (weight H T s) ν →
    rawDeriv ν H T F s → rawDeriv ν H T (fun _ => 1) s →
    let G := fun u : ℝ => ν.tilted (fun x => H x + u * T x)
    HasDerivAt (fun u => ∫ x, F x ∂G u)
      ((∫ x, F x * T x ∂G s) - (∫ x, F x ∂G s) * (∫ x, T x ∂G s)) s

def StIpFixedStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side}, auxFacts p d L →
    ∀ f : Obs d L, Bdd f → IsProbabilityMeasure (ambient d L) ∧
    ∀ᵐ e ∂ambient d L, ∀ s ∈ Icc (0 : ℝ) 1,
      regularAt p s e ∧ MemLp (obs f ∘ readData e) 2 (stGibbs p s e) ∧
      HasDerivAt (fun u => thermal p (obs f) u e) (cov p f s e) s

def StIpReadStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side),
    Measurable (Function.uncurry (readData (d := d) (L := L))) ∧
    Measurable (Function.uncurry (baseEnergy (d := d) (L := L) p)) ∧
    Measurable (terminal d L)

def StIpBaseKernelStatement : Prop :=
  ∀ (d : Dim) (L : Side),
    Measurable (base (d := d) (L := L)) ∧ ∀ e : Env d L, base e Set.univ = Fintype.card (X d L)

def StIpThermalMeasStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side},
    Measurable (base (d := d) (L := L)) → (∀ e : Env d L, base e Set.univ = Fintype.card (X d L)) →
    Measurable (Function.uncurry (readData (d := d) (L := L))) →
    Measurable (Function.uncurry (baseEnergy (d := d) (L := L) p)) →
    Measurable (terminal d L) → ∀ F : Data d L → ℝ, Measurable F →
    Measurable (Function.uncurry (thermal p F))

def StIpRealizationStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (s : ℝ),
    (∀ᵐ e ∂ambient d L, regularAt p s e) →
    ∀ F : Data d L → ℝ, Measurable F → bounded F → Integrable (thermal p F s) (ambient d L) →
      (∫ e, thermal p F s e ∂ambient d L) =
        leafMean p s (fun w z σ => F (w, z, σ))

def StIpBoundStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (s : ℝ),
    IsProbabilityMeasure (ambient d L) → (∀ᵐ e ∂ambient d L, regularAt p s e) →
    ∀ F : Data d L → ℝ, bounded F → Measurable (thermal p F s) →
      Integrable (thermal p F s) (ambient d L)

def StIpProjectionStatement : Prop :=
  StBoundedPathStatement → ∀ (p : Parameters) {d : Dim} {L : Side},
    pathFacts p d L → IsProbabilityMeasure (ambient d L) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ᵐ e ∂ambient d L, regularAt p s e) →
    Measurable (terminal d L) ∧
    (∀ F : Data d L → ℝ, Measurable F → Measurable (Function.uncurry (thermal p F))) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, boundedTransfer p d L s

def StIpCapStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (s : ℝ),
    boundedTransfer p d L s → ∀ (F : Data d L → ℝ) (m A : ℝ), Measurable F →
    pathInt p s (fun z σ => (readPath F z σ - m)^2) →
    pathMean p s (fun z σ => (readPath F z σ - m)^2) ≤ A →
    ∀ n : ℕ, Integrable (thermal p (cap F m n) s) (ambient d L) ∧
      (∫ e, thermal p (cap F m n) s e ∂ambient d L) ≤ A

def StIpCapLimitStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (s : ℝ) (F : Data d L → ℝ) (m : ℝ)
    (e : Env d L), IsProbabilityMeasure (stGibbs p s e) →
    MemLp (F ∘ readData e) 2 (stGibbs p s e) →
    Tendsto (fun n => thermal p (cap F m n) s e) atTop
      (𝓝 (thermal p (fun x => (F x - m)^2) s e))

def StIpFatouStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (U : ℕ → Ω → ℝ) (V : Ω → ℝ) (A : ℝ),
    (∀ n x, 0 ≤ U n x) → (∀ n, Integrable (U n) ν ∧ (∫ x, U n x ∂ν) ≤ A) →
    (∀ᵐ x ∂ν, Tendsto (fun n => U n x) atTop (𝓝 (V x))) →
    Integrable V ν ∧ (∫ x, V x ∂ν) ≤ A

def StIpMomentStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (s : ℝ),
    boundedTransfer p d L s → ∀ (F : Data d L → ℝ) (A : ℝ), Measurable F →
    (∀ᵐ e ∂ambient d L, IsProbabilityMeasure (stGibbs p s e) ∧
      MemLp (F ∘ readData e) 2 (stGibbs p s e)) →
    Spread p s (readPath F) A → ∃ m : ℝ, ST.Ip.moment p s F m A

def StIpThermalCSStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (F T : Ω → ℝ) (a b : ℝ), MemLp F 2 ν → MemLp T 2 ν →
      |(∫ x, F x * T x ∂ν) - (∫ x, F x ∂ν) * (∫ x, T x ∂ν)| ≤
        Real.sqrt (∫ x, (F x - a)^2 ∂ν) * Real.sqrt (∫ x, (T x - b)^2 ∂ν)

def StIpAnnealedCSStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (D U V : Ω → ℝ) (A B : ℝ),
    Measurable D → (∀ x, 0 ≤ U x) → (∀ x, 0 ≤ V x) →
    Integrable U ν → (∫ x, U x ∂ν) ≤ A → Integrable V ν → (∫ x, V x ∂ν) ≤ B →
    (∀ᵐ x ∂ν, |D x| ≤ Real.sqrt (U x) * Real.sqrt (V x)) →
    Integrable D ν ∧ (∫ x, |D x| ∂ν) ≤ Real.sqrt A * Real.sqrt B

def StIpScoreStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side} (s : ℝ) (f : Obs d L) (A B : ℝ),
    Measurable (Function.uncurry f) → Measurable (terminal d L) →
    (∀ F : Data d L → ℝ, Measurable F → Measurable (Function.uncurry (thermal p F))) →
    boundedTransfer p d L s →
    (∀ᵐ e ∂ambient d L, regularAt p s e ∧ MemLp (obs f ∘ readData e) 2 (stGibbs p s e)) →
    Spread p s (liftObs f) A → Spread p s (field d L) B →
    Measurable (Function.uncurry (cov p f)) ∧ Integrable (cov p f s) (ambient d L) ∧
      (∫ e, |cov p f s e| ∂ambient d L) ≤ Real.sqrt A * Real.sqrt B

def StIpProductStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (D : ℝ → Ω → ℝ) (C : ℝ), 0 ≤ C → Measurable (Function.uncurry D) →
    (∀ s ∈ Icc (0 : ℝ) 1, Integrable (D s) ν ∧ (∫ e, |D s e| ∂ν) ≤ C) →
    Integrable (Function.uncurry D) (unitTime.prod ν) ∧
      (∫ s, ∫ e, |D s e| ∂ν ∂unitTime) ≤ C

def StIpFTCStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (M D : ℝ → Ω → ℝ), Integrable (M 0) ν → Integrable (M 1) ν →
    (∀ᵐ e ∂ν, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => M u e) (D s e) s) →
    Integrable (Function.uncurry D) (unitTime.prod ν) →
    |(∫ e, M 1 e ∂ν) - (∫ e, M 0 e ∂ν)| ≤ ∫ s, ∫ e, |D s e| ∂ν ∂unitTime

end Parisi
