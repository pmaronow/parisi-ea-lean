module
public import Parisi.Spatial.Spectrum
public import Parisi.Core.Limits

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def smOsc (k s : Torus d L) : ℝ := 2 * (1 - (wave k s).re)

def smEnergy (A : Finset (Torus d L)) (W : Vec d L) (s : Torus d L) : ℝ :=
  ∑ k ∈ A, smOsc k s * W k

def SmInvariant (W : Vec d L) : Prop :=
  ∀ (π : Equiv.Perm (Axis d)) (b : Axis d → Bool) (k : Torus d L),
    W (permuteAxes π b k) = W k

def smAxisCost (s : Torus d L) (j : Axis d) : ℝ :=
  (min (s j).val (-s j).val : ℝ) ^ 2

def SmUnitWaveStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k s : Torus d L),
    ‖1 - wave k s‖ ^ 2 = smOsc k s ∧ smOsc k s ≤ 4

def SmPowerStatement : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ n : ℕ, 1 - (z ^ n).re ≤ (n : ℝ) ^ 2 * (1 - z.re)

def SmShortStatement : Prop :=
  ∀ (L : Side) (x k : ZMod L.val),
    (ZMod.stdAddChar (x*k)).re = (ZMod.stdAddChar k ^ min x.val (-x).val).re

def SmRealProductStatement : Prop :=
  ∀ (d : Dim) (c : Axis d → ℝ), (∀ j, |c j| ≤ 1) →
    1 - ∏ j, c j ≤ ∑ j, (1 - c j)

def SmBoolProductStatement : Prop :=
  ∀ (d : Dim) (z : Axis d → ℂ),
    mean (fun b : Axis d → Bool =>
      2 * (1 - (∏ j, if b j then starRingEnd ℂ (z j) else z j).re)) =
    2 * (1 - ∏ j, (z j).re)

def SmFlipWaveStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k s : Torus d L) (b : Axis d → Bool),
    wave (permuteAxes (Equiv.refl _) b k) s =
      ∏ j, if b j then starRingEnd ℂ (ZMod.stdAddChar (s j * k j))
            else ZMod.stdAddChar (s j * k j)

def SmAxisPhaseStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : Torus d L) (j : Axis d),
    smOsc k (axis j) = 2 * (1 - (ZMod.stdAddChar (k j)).re)

def SmSignedMapStatement : Prop :=
  ∀ (d : Dim) (L : Side) (π : Equiv.Perm (Axis d)) (b : Axis d → Bool),
    Function.Bijective (permuteAxes (L := L) π b) ∧
    ∀ k x : Torus d L,
      wave (permuteAxes π b k) (-(permuteAxes π b x)) = wave k (-x)

def SmCutoffStatement : Prop :=
  ∀ (d : Dim) (L : Side), SmInvariant (lam (d := d) (L := L))

def SmMeanSwapStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Nonempty I] (A : Finset J) (W : J → ℝ)
    (f : I → J → ℝ) (r : ℝ), (∀ i, ∑ k ∈ A, f i k * W k = r) →
    r = ∑ k ∈ A, mean (fun i => f i k) * W k

def SmAxisMeanStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : Torus d L),
    mean (fun j => 2 * (1 - (ZMod.stdAddChar (k j)).re)) = 2 * (1 - lam k)

def SmSignCostStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k s : Torus d L),
    mean (fun b : Axis d → Bool => smOsc (permuteAxes (Equiv.refl _) b k) s) ≤
      ∑ j, smAxisCost s j * smOsc k (axis j)

def SmReindexStatement : Prop :=
  ∀ (d : Dim) (L : Side) (W : Vec d L), SmInvariant W →
    ∀ (π : Equiv.Perm (Axis d)) (b : Axis d → Bool) (s : Torus d L),
      ∑ k ∈ highModes d L, smOsc (permuteAxes π b k) s * W k =
        smEnergy (highModes d L) W s

def SmAxesStatement : Prop :=
  ∀ (d : Dim) (L : Side) (W : Vec d L), SmInvariant W →
    ∀ j : Axis d, smEnergy (highModes d L) W (axis j) =
      smEnergy (highModes d L) W (unit d L)

def SmAngularStatement : Prop :=
  ∀ (d : Dim) (L : Side) (W : Vec d L), SmInvariant W → (∀ k, 0 ≤ W k) →
    smEnergy (highModes d L) W (unit d L) =
      2 * ∑ k ∈ highModes d L, (1 - lam k) * W k ∧
    ∀ s : Torus d L, smEnergy (highModes d L) W s ≤
      lengthSq s * smEnergy (highModes d L) W (unit d L)

end Parisi
