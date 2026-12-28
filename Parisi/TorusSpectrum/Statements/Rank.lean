module
public import Parisi.Spatial.Spectrum

@[expose] public section
noncomputable section
open Filter Topology
namespace Parisi
open Spatial

def TSCoordinateStatement : Prop :=
  ∀ (L : Side) (a : ZMod L.val), |(ZMod.stdAddChar a).re| ≤ 1

def TSMeanZeroStatement : Prop :=
  ∀ L : Side, (∑ a : ZMod L.val, (ZMod.stdAddChar a).re) = 0

def TSChordStatement : Prop :=
  ∀ h x : ℝ, |x| ≤ 1 →
    Real.exp (h * x) ≤ Real.cosh h + x * ((Real.exp h - Real.exp (-h)) / 2)

def TSCycleMomentStatement : Prop :=
  ∀ (L : Side) (h : ℝ),
    ∑ a : ZMod L.val, Real.exp (h * (ZMod.stdAddChar a).re) ≤
      L.val * Real.exp (h ^ 2 / 2)

def TSSumChordStatement : Prop :=
  TSChordStatement → TSCoordinateStatement → TSMeanZeroStatement → TSCycleMomentStatement

def TSFactorStatement : Prop :=
  ∀ (d : Dim) (L : Side) (h : ℝ),
    (∑ k : Torus d L, Real.exp (h * (d.val * lam k))) =
      (∑ a : ZMod L.val, Real.exp (h * (ZMod.stdAddChar a).re)) ^ d.val

def TSMomentStatement : Prop :=
  ∀ (d : Dim) (L : Side) (h : ℝ),
    ∑ k : Torus d L, Real.exp (h * (d.val * lam k)) ≤
      Fintype.card (Torus d L) * Real.exp (d.val * h ^ 2 / 2)

def TSPowerStatement : Prop :=
  ∀ (d : Dim) (L : Side) (h a : ℝ), 0 ≤ a → a ≤ L.val * Real.exp (h ^ 2 / 2) →
    a ^ d.val ≤ Fintype.card (Torus d L) * Real.exp (d.val * h ^ 2 / 2)

def TSMarkovStatement : Prop :=
  ∀ (n u x : ℝ), 0 ≤ n → 0 ≤ u →
    (if u < |x| then (1 : ℝ) else 0) ≤
      Real.exp (-(n * u ^ 2)) * (Real.exp (u * (n * x)) + Real.exp (-u * (n * x)))

def TSCountStatement : Prop :=
  TSMarkovStatement → ∀ (d : Dim) (L : Side) (u : ℝ), 0 ≤ u →
    (((Finset.univ.filter fun k : Torus d L => u < |lam k|).card : ℝ)) ≤
      Real.exp (-(d.val * u ^ 2)) *
        ((∑ k : Torus d L, Real.exp (u * (d.val * lam k))) +
         (∑ k : Torus d L, Real.exp (-u * (d.val * lam k))))

def TSTailArithmeticStatement : Prop :=
  ∀ (n N u c a b : ℝ), 0 < N →
    c ≤ Real.exp (-(n * u ^ 2)) * (a + b) →
    a ≤ N * Real.exp (n * u ^ 2 / 2) → b ≤ N * Real.exp (n * (-u) ^ 2 / 2) →
    c / N ≤ 2 * Real.exp (-(n * u ^ 2) / 2)

def TSTailStatement : Prop :=
  ∀ (d : Dim) (L : Side) (u : ℝ), 0 ≤ u →
    ((Finset.univ.filter fun k : Torus d L => u < |lam k|).card : ℝ) /
      Fintype.card (Torus d L) ≤ 2 * Real.exp (-(d.val * u ^ 2) / 2)

def TSEtaSquareStatement : Prop :=
  ∀ d : Dim, 0 ≤ eta d ∧ d.val * eta d ^ 2 = (Real.log d.val) ^ 6

def TSEtaLowerStatement : Prop :=
  ∀ᶠ d : Dim in atTop, 1 / (2 * (d.val : ℝ)) ≤ eta d

def TSEtaLimitStatement : Prop :=
  Tendsto eta atTop (𝓝 0)

def TSCutoffStatement : Prop :=
  ∀ᶠ d : Dim in atTop, 1 / (2 * (d.val : ℝ)) ≤ eta d ∧ eta d < 1 / 2

def TSRankStatement : Prop :=
  ∀ (d : Dim) (L : Side), rho d L ≤ 2 * Real.exp (-(Real.log d.val) ^ 6 / 2)

def TSCountsStatement : Prop :=
  TSCutoffStatement ∧ TSRankStatement

end Parisi
