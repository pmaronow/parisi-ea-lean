module
public import Parisi.PinnedPairing.Statements.Expectations

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def ppCov (n : ℕ) (Y : Field d L) : Prop :=
  FieldFirst n Y ∧ ∀ σ a x, Y (move σ a) x = Y σ (a+x)

def ppOrd (F : Form d L) (e : Emission d L) : Test d L :=
  fun σ => F.value σ 0 * applyChain e.chain e.shift.field σ 0

def ppCross (d : Dim) (L : Side) : Test d L :=
  fun σ => gradLo d L σ 0 * gradHi d L σ 0

def ppEnergy (Y : Field d L) (c : ℝ) : Prop :=
  ∀ σ, sizeSq (Y σ) ≤ c * Fintype.card (Torus d L)

def ppFormStatement : Prop :=
  ∀ {d : Dim} {L : Side} (G : Form d L) (n R : ℕ), G.Small n R →
    ppCov n G.value ∧ ppEnergy G.value 1

def ppProjectionCovStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L) (a b n : ℕ) (M : Mat d L),
    ppGeometry d L → IsProjection M → a < n → b < n →
    ppCov n (fun σ => act M (raw s a b σ))

def ppShiftStatement : Prop :=
  ∀ {d : Dim} {L : Side} (S : Shift d L) (r : Torus d L) (n R : ℕ),
    ppGeometry d L → SpectrumFacts d L → S.OK r n R → ppCov n S.field

def ppMatrixSlotsStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (n : ℕ),
    (∀ C, Factor.mult C ∈ J → FieldFirst n C.value) →
    ∀ σ τ : Config d L, (∀ j < n, σ j = τ j) → matrix J σ false = matrix J τ false

def ppActionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (r : Torus d L) (n R : ℕ) (Y : Field d L),
    chainFacts d L → chainOK J r n R →
    (∀ σ τ : Config d L, (∀ j < n, σ j = τ j) → matrix J σ false = matrix J τ false) →
    ppCov n Y → ppCov n (applyChain J Y)

def ppOddActionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (r : Torus d L) (n R : ℕ) (Y : Field d L),
    chainFacts d L → chainOK J r n R → ppCov n Y → IsOdd r Y →
    ∀ σ, applyChain J Y (flipped σ r) 0 = -applyChain J Y σ 0

def ppSymmetricStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L →
    ∀ (σ : Config d L) (f : Factor d L) x y, factorValue false σ f x y = factorValue false σ f y x

def ppTransposeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (σ : Config d L),
    (∀ (f : Factor d L) x y, factorValue false σ f x y = factorValue false σ f y x) →
    ∀ X Y : Vec d L,
      mean (fun x => X x * act (matrix J σ) Y x) =
      mean (fun x => Y x * act (matrix J.reverse σ) X x)

def ppLowStatement : Prop :=
  ∀ (d : Dim) (L : Side), chainFacts d L →
    (convolve (0 : Torus d L) false = mul (torusK d L) (low d L)) ∧
    ∀ σ, gradLo d L σ = act (convolve 0) (phiDiff (unit d L) 0 1 σ)

def ppMixedActionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (B : Finset (Torus d L)) (k : ℕ),
    (∀ σ x, (ppMask B 2 k).value σ x = hits 2 k B (move σ x)) →
    (∀ σ, gradLo d L σ = act (convolve 0) (phiDiff (unit d L) 0 1 σ)) →
    ppCov 2 (gradLo d L) → ppCov 2 (gradHi d L) →
    ∀ σ x, hits 2 k B (move σ x) * ppCross d L (move σ x) =
      2 * ((ppAxis d L).field σ x * applyChain (ppMixedWord B k) (ppHalf d L) σ x)

def ppGradCovStatement : Prop :=
  ∀ (d : Dim) (L : Side), ppGeometry d L → SpectrumFacts d L →
    ppCov 2 (gradLo d L) ∧ ppCov 2 (gradHi d L)

def ppDiffEnergyStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L) (Y : Vec d L), sizeSq (diff s Y) ≤ 4 * sizeSq Y

def ppSpinEnergyStatement : Prop :=
  ∀ {d : Dim} {L : Side} (σ : Config d L) (a b : ℕ),
    sizeSq (u σ a b) = Fintype.card (Torus d L)

def ppProjectionEnergyStatement : Prop :=
  ∀ {d : Dim} {L : Side} (M : Mat d L) (s b : Torus d L) (a a' : ℕ), OpBound M 1 →
    OpBound (torusK d L) 1 →
    (∀ Y : Vec d L, sizeSq (diff s Y) ≤ 4 * sizeSq Y) →
    (∀ σ : Config d L, sizeSq (u σ a a') = Fintype.card (Torus d L)) →
    ppEnergy (fun σ x => act M (raw s a a' σ) (x+b)) 4

def ppLowEnergyStatement : Prop :=
  ∀ (d : Dim) (L : Side), SpectrumFacts d L →
    (∀ σ, gradLo d L σ = act (mul (torusK d L) (low d L)) (phiDiff (unit d L) 0 1 σ)) →
    (∀ Y : Vec d L, sizeSq (diff (unit d L) Y) ≤ 4 * sizeSq Y) →
    (∀ σ : Config d L, sizeSq (u σ 0 1) = Fintype.card (Torus d L)) →
    ppEnergy (gradLo d L) 1

def ppChainEnergyStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (r : Torus d L) (n R : ℕ) (Y : Field d L),
    SpectrumFacts d L → chainFacts d L → chainOK J r n R →
    ppEnergy Y 4 → ppEnergy (applyChain J Y) 4

def ppCauchyStatement : Prop :=
  ∀ {d : Dim} {L : Side} (X Y : Field d L) (n : ℕ),
    ppCov n X → ppCov n Y → ppEnergy X 1 → ppEnergy Y 4 →
    ∀ σ, mean (fun x => |X (move σ x) 0 * Y (move σ x) 0|) ≤ 2

def ppActCovStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (r : Torus d L) (n R : ℕ) (Y : Field d L),
    chainFacts d L → chainOK J r n R → ppCov n Y → ppCov n (applyChain J Y)

def ppHighEnergyStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L →
    (∀ S : Shift d L, ppEnergy S.field 4) ∧ ppEnergy (gradHi d L) 4

def ppGradEnergyStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L → chainFacts d L → ppEnergy (gradLo d L) 1

def ppOrdinarySizeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F : Form d L) (e : Emission d L) (r : Torus d L)
    (m n v R : ℕ), ppGeometry d L → SpectrumFacts d L → chainFacts d L →
    F.Small n R → e.OK r m n v R →
    First n (ppOrd F e) ∧ ∀ σ, mean (fun x => |ppOrd F e (move σ x)|) ≤ 2

def ppCrossSizeStatement : Prop :=
  ∀ (d : Dim) (L : Side), ppGeometry d L → SpectrumFacts d L → chainFacts d L →
    First 2 (ppCross d L) ∧ ∀ σ, mean (fun x => |ppCross d L (move σ x)|) ≤ 2

end Parisi
