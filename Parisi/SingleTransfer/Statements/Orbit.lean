module
public import Parisi.SingleTransfer.Statements.Variance

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Parisi
open Spatial Parisi.ST Local Contracts

namespace ST
variable {d : Dim} {L : Side}

def gauged (f : Obs d L) : Obs d L :=
  fun w σ => mean fun τ => f (gaugeNoise τ w) (spinProduct τ σ)

def gaugeB (b : W d L → ℝ) (w : W d L) : ℝ :=
  mean fun τ => b (gaugeNoise τ w)

def translated (f : Obs d L) (a : Torus d L) : Obs d L :=
  fun w σ => f (shiftW a w) (shiftX a σ)

def total (f : Obs d L) : Obs d L := fun w σ => ∑ a, translated f a w σ

def totalB (Z : Finset (Col d L)) (b : W d L → ℝ) (w : W d L) : ℝ :=
  Z.card * ∑ a, b (shiftW a w)

def hits (Z : Finset (Col d L)) (j : Col d L) : Finset (Torus d L) :=
  Finset.univ.filter fun a => shiftCol (-a) j ∈ Z

def SmoothBound (f : Obs d L) (b : W d L → ℝ) : Prop :=
  (∀ σ, ContDiff ℝ ∞ fun w => f w σ) ∧ ∀ w σ, energyGrad (fun v => f v σ) w ≤ b w

def Sizes (b : W d L → ℝ) : Prop := Measurable b ∧ (∃ B : ℝ, ∀ w, |b w| ≤ B)

def MeanId (p : Parameters) (f g : Obs d L) (c : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, pathMean p s (liftObs g) = c * pathMean p s (liftObs f)

def Orbit (p : Parameters) (Z : Finset (Col d L)) (f : Obs d L) (b : W d L → ℝ) : Prop :=
  ∃ (S : Obs d L) (u : W d L → ℝ), Bdd S ∧ Measurable (Function.uncurry S) ∧
    GaugeInv S ∧ EnergyControl S u ∧
    (∫ w, u w ∂μ d L) = sumBound Z b ∧ 0 ≤ sumBound Z b ∧ MeanId p f S (nSites d L)

end ST

def StRegularDataStatement : Prop :=
  ∀ {d : Dim} {L : Side} {f : Obs d L} {b : W d L → ℝ}, Regular f b →
    Measurable (Function.uncurry f) ∧ Sizes b ∧ 0 ≤ ∫ w, b w ∂μ d L

def StGaugeBasicStatement : Prop :=
  ∀ {d : Dim} {L : Side} {Z : Finset (Col d L)} {f : Obs d L} {b : W d L → ℝ},
    Uses Z f → Bdd f → Sizes b → Uses Z (gauged f) ∧ Bdd (gauged f) ∧
    GaugeInv (gauged f) ∧ NoisyBound (gaugeB b)

def StGaugeGradStatement : Prop :=
  ∀ {d : Dim} {L : Side} {f : Obs d L} {b : W d L → ℝ},
    Regular f b → ∀ (τ : X d L) w σ,
      ContDiff ℝ ∞ (fun v => f (gaugeNoise τ v) (spinProduct τ σ)) ∧
      energyGrad (fun v => f (gaugeNoise τ v) (spinProduct τ σ)) w ≤ b (gaugeNoise τ w)

def StMeanGradStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (g : J → (I → ℝ) → ℝ) (u : J → ℝ) (w : I → ℝ),
    (∀ j, ContDiff ℝ ∞ (g j) ∧ energyGrad (g j) w ≤ u j) →
    ContDiff ℝ ∞ (fun v => mean fun j => g j v) ∧
    energyGrad (fun v => mean fun j => g j v) w ≤ mean u

def StGaugeIntegralStatement : Prop :=
  GaugeStatement → ∀ {d : Dim} {L : Side} (b : W d L → ℝ), Sizes b →
    (∫ w, gaugeB b w ∂μ d L) = ∫ w, b w ∂μ d L

def StGaugeMeanStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side}, pathFacts p d L → Stable p d L →
    ∀ f : Obs d L, Measurable (Function.uncurry f) → Bdd f → MeanId p f (gauged f) 1

def StGaugeStepStatement : Prop :=
  GaugeStatement → ∀ (p : Parameters) {d : Dim} {L : Side}, pathFacts p d L → Stable p d L →
    ∀ {Z : Finset (Col d L)} {f : Obs d L} {b : W d L → ℝ}, Uses Z f → Regular f b →
    Uses Z (gauged f) ∧ Bdd (gauged f) ∧ GaugeInv (gauged f) ∧
      NoisyBound (gaugeB b) ∧ SmoothBound (gauged f) (gaugeB b) ∧
      (∫ w, gaugeB b w ∂μ d L) = ∫ w, b w ∂μ d L ∧ MeanId p f (gauged f) 1

def StTotalBasicStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) {f : Obs d L} {b : W d L → ℝ},
    (∀ (a : Torus d L) σ i, feature (shiftX a σ) i = feature σ (shiftCol a i)) →
    Bdd f → GaugeInv f → NoisyBound b →
    Bdd (total f) ∧ GaugeInv (total f) ∧ NoisyBound (totalB Z b)

def StTotalIntegralStatement : Prop :=
  ∀ {d : Dim} {L : Side} (Z : Finset (Col d L)) {b : W d L → ℝ},
    (∀ a : Torus d L, Preserves (shiftW a)) → NoisyBound b →
    (∫ w, totalB Z b w ∂μ d L) = sumBound Z b

def StTotalMeanStatement : Prop :=
  ∀ (p : Parameters) {d : Dim} {L : Side}, pathFacts p d L → Stable p d L →
    ∀ {f : Obs d L} {b : W d L → ℝ}, Bdd f → SmoothBound f b →
      Measurable (Function.uncurry (total f)) ∧ MeanId p f (total f) (nSites d L)

def StHitCountStatement : Prop :=
  ∀ {d : Dim} {L : Side} {Z : Finset (Col d L)}, FreeOn Z →
    (∀ (a : Torus d L) i, shiftCol (-a) (shiftCol a i) = i) →
    ∀ j, (hits Z j).card ≤ Z.card

def StZeroColumnStatement : Prop :=
  ∀ {d : Dim} {L : Side} {Z : Finset (Col d L)} {f : Obs d L} {b : W d L → ℝ},
    Uses Z f → SmoothBound f b → ∀ a : Torus d L,
      (∀ i, shiftCol (-a) (shiftCol a i) = i) →
      ∀ (j : Col d L), a ∉ hits Z j → ∀ w σ,
        fderiv ℝ (fun v => translated f a v σ) w (Pi.single j 1) = 0

def StShiftGradStatement : Prop :=
  ∀ {d : Dim} {L : Side} {f : Obs d L} {b : W d L → ℝ}, SmoothBound f b →
    ∀ (a : Torus d L), Function.Bijective (shiftCol a) →
      SmoothBound (translated f a) (fun w => b (shiftW a w))

def StSparseSumStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J]
    (H : I → Finset J) (k : ℕ) (g : J → (I → ℝ) → ℝ) (u : J → ℝ) (w : I → ℝ),
    (∀ i, (H i).card ≤ k) →
    (∀ a i, a ∉ H i → fderiv ℝ (g a) w (Pi.single i 1) = 0) →
    (∀ a, ContDiff ℝ ∞ (g a) ∧ energyGrad (g a) w ≤ u a) →
    ContDiff ℝ ∞ (fun v => ∑ a, g a v) ∧
    energyGrad (fun v => ∑ a, g a v) w ≤ k * ∑ a, u a

def StSumGradStatement : Prop :=
  ∀ {d : Dim} {L : Side} {Z : Finset (Col d L)} {f : Obs d L} {b : W d L → ℝ},
    FreeOn Z → Uses Z f → SmoothBound f b → SmoothBound (total f) (totalB Z b)

def StNoiseLiftStatement : Prop :=
  ∀ {d : Dim} {L : Side} {f : Obs d L} {u : W d L → ℝ},
    SmoothBound f u → NoisyBound u → EnergyControl f u

def StOrbitStatement : Prop :=
  GeometryStatement → GaugeStatement → ∀ (p : Parameters) {d : Dim} {L : Side},
    pathFacts p d L → Stable p d L →
    ∀ (Z : Finset (Col d L)) (f : Obs d L) (b : W d L → ℝ),
      Active p Z → Uses Z f → Regular f b → Orbit p Z f b

end Parisi
