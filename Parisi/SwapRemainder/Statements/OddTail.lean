module
public import Parisi.SwapRemainder.Statements.OddTools

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def sROddU (N : Node d L) (F : Spatial.Field d L) : Spatial.Field d L :=
  fun σ y => ∑ x, interaction N F x y σ

def sROddW (N : Node d L) (F : Spatial.Field d L) (b s : Torus d L) : Spatial.Field d L :=
  fun σ y => -N.input.value σ y * act (sRTranspose (column N.chain b s σ)) (F σ) y

def sROddGap (U W : Spatial.Field d L) (b s : Torus d L) : Spatial.Field d L :=
  fun σ y => |oneSwap b s y (fun τ => U τ y) σ - W σ y|

def sROddOscAt (F : Spatial.Field d L) (s : Torus d L) : Spatial.Field d L :=
  fun σ x => Real.sqrt (∑ y, (F σ x - swapTest y (y+s) (fun τ => F τ x) σ)^2)

def sROddRowSum (M : Mat d L) (F : Spatial.Field d L) (b s : Torus d L) (σ : Config d L) : ℝ :=
  ∑ x, ∑ y, |M x y| * |F σ x - oneSwap b s y (fun τ => F τ x) σ|

def SROddSupportStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (N : Node d L) (F : Spatial.Field d L) (b s : Torus d L),
    FieldFirst n F → FieldFirst n N.input.value →
    (∀ x y, First n (fun σ => matrix N.chain σ false x y)) →
      (∀ x y, First n (interaction N F x y)) ∧
      FieldFirst n (sROddU N F) ∧ FieldFirst n (sROddW N F b s)

def SROddNormStatement : Prop :=
  ∀ (d : Dim) (L : Side) (N : Node d L) (F : Spatial.Field d L) (b s : Torus d L)
    (σ : Config d L) (a c : ℝ), (∀ y, |N.input.value σ y| ≤ 1) →
    OpBound (sRTranspose (matrix N.chain σ)) a →
    OpBound (sRTranspose (column N.chain b s σ)) c →
      sizeSq (sROddU N F σ) ≤ a^2 * sizeSq (F σ) ∧
      sizeSq (sROddW N F b s σ) ≤ c^2 * sizeSq (F σ)

def SROddGapStatement : Prop :=
  ∀ (d : Dim) (L : Side) (N : Node d L) (F : Spatial.Field d L) (b s : Torus d L)
    (σ : Config d L), antisymmetric N.input b s → (∀ y, |N.input.value σ y| ≤ 1) →
    (∑ y, sROddGap (sROddU N F) (sROddW N F b s) b s σ y) ≤
      sROddRowSum (column N.chain b s σ) F b s σ

def SROddRowsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (M : Mat d L) (F : Spatial.Field d L) (b s : Torus d L)
    (σ : Config d L) (a : ℝ), RowBound M a →
      sROddRowSum M F b s σ ≤ a * ∑ x, sROddOscAt F s σ x

def SROddOscStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System),
    sRFinite (expect (d := d) (L := L) p i ∅) → sROddMeanOrder p d L i →
    ∀ (n : ℕ) (U W F : Spatial.Field d L) (b s : Torus d L) (a : ℝ),
      FieldFirst n U → FieldFirst n W → FieldFirst n F → 0 ≤ a →
      (∀ σ, (∑ y, sROddGap U W b s σ y) ≤ a * ∑ x, sROddOscAt F s σ x) →
        0 ≤ osc p i F ∧
        mean (fun y => expect p i ∅ (fun σ => sROddGap U W b s σ y)) ≤ a * osc p i F

def SROddScaleStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (i : System) (F : Spatial.Field d L)
    (m n j R : ℕ) (s : Torus d L) (X u v e : ℝ),
    0 < C → 4 ≤ m → radius s ≤ 3*R →
    0 ≤ 2 * w d j → 0 ≤ 3 * wRow d j → 0 ≤ osc p i F →
    u ≤ 2 * w d j * rms p i F → v ≤ 3 * w d j * rms p i F →
    e ≤ 3 * wRow d j * osc p i F →
    X ≤ wordCost C n m * (1 + (radius s:ℝ))^m * (hMoment p d L i m * (u + v) + e) →
      X ≤ tailSize p (6*C) i F m n j R

def SROddTailStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (i : System), 0 < C →
    sRPathLaw p d L i → sRLinear p d L i → sRChainTools p d L i →
    tailFacts p C d L i → oddTail p (6*C) d L i

end Parisi
