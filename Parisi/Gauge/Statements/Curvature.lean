module
public import Parisi.Gauge.Statements.Density

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Parisi
open Local

def gaugeLine {I : Type} (f : (I → ℝ) → ℝ) (z w : I → ℝ) (r : ℝ) : ℝ :=
  f (z + r • w)

def gaugePortLog {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (a : Noise V) (e : Fin n ≃ Features V) (x : Fin n → ℝ) : ℝ :=
  Real.log (SpinGlass.monomialPartition (gaugeSites V ∘ e) (gaugeSquares a ∘ e) x)

def GaugeEntriesStatement : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), ContDiff ℝ 2 f →
    ∀ (x : Fin n → ℝ) (i j : Fin n), SpinGlass.Internal.coordinateHessian f x i j =
      fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1)

def GaugeQuadraticStatement : Prop :=
  ∀ (n : ℕ) (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, A i j = B (Pi.single j 1) (Pi.single i 1)) →
    ∀ u : Fin n → ℝ, B u u = dotProduct u (A.mulVec u)

def GaugeLineRuleStatement : Prop :=
  ∀ (I : Type) [Fintype I] (f : (I → ℝ) → ℝ), ContDiff ℝ 2 f →
    ∀ z w, ContDiff ℝ 2 (gaugeLine f z w) ∧
      deriv (deriv (gaugeLine f z w)) 0 = secondDir f z w

def GaugeMonomialStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V) (n : ℕ) (e : Fin n ≃ Features V),
    ContDiff ℝ 2 (gaugePortLog a e) ∧ ∀ x u : Fin n → ℝ,
      0 ≤ dotProduct u ((SpinGlass.Internal.coordinateHessian (gaugePortLog a e) x).mulVec u)

def GaugeReindexStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeDictionary a →
    ∀ (n : ℕ) (e : Fin n ≃ Features V) (z w : Noise V),
      gaugeLine (gaugeLogPartition a) z w =
        gaugeLine (gaugePortLog a e) (gaugeReflect a z ∘ e) (gaugeReflect a w ∘ e)

def GaugeLogCurvatureStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V),
    ContDiff ℝ 2 (gaugeLogPartition a) → ∀ z w, 0 ≤ secondDir (gaugeLogPartition a) z w

def GaugeSmoothStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeRegular a →
    ContDiff ℝ 2 (gaugeLogPartition a) ∧ ∀ t, ContDiff ℝ ∞ (gaugePotential a t)

def GaugeBackgroundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V) (t : Option (Spin V)) (z w : Noise V),
    ∃ b c : ℝ, ∀ r : ℝ,
      gaugeLine (gaugeBackground a t) z w r = c + b * r + sqNorm w * r ^ 2 / 2

def GaugePolynomialStatement : Prop :=
  ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f → ∀ b c q k : ℝ,
    deriv (deriv (fun r => c + b * r + q * r ^ 2 / 2 + k * f r)) 0 =
      q + k * deriv (deriv f) 0

def GaugeCurvatureStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeRegular a →
    ∀ t, ContDiff ℝ ∞ (gaugePotential a t) ∧ ∀ z, curvature 1 (gaugePotential a t) z

def GaugeStrongStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeRegular a →
    ∀ (t : Option (Spin V)) (P : Law (Noise V)),
      0 < gaugeMass a t → gaugeNormalized a t P → strongLaw 1 P

end Parisi
