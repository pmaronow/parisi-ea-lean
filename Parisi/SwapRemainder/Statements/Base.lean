module
public import Parisi.Spatial.Expansion
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

abbrev SRTuple (d : Dim) (L : Side) (n : ℕ) := Fin n → Spin (Torus d L)

abbrev sRFill {n : ℕ} (z : SRTuple d L n) : Config d L :=
  Spatial.fill n z

def sRFinite (E : Test d L → ℝ) : Prop :=
  ∀ n : ℕ, ∃ q : SRTuple d L n → ℝ, (∀ z, 0 ≤ q z) ∧ (∑ z, q z) = 1 ∧
    ∀ U : Test d L, First n U → E U = ∑ z, q z * U (sRFill z)

def sRPair (E : Test d L → ℝ) : Prop :=
  ∀ (a a' : ℕ), a ≠ a' → ∀ f : Spin (Torus d L) → Spin (Torus d L) → ℝ,
    E (fun σ => f (σ a) (σ a')) = E (fun σ => f (σ 0) (σ 1))

def sRPathLaw (p : Parameters) (d : Dim) (L : Side) (i : System) : Prop :=
  sRFinite (expect (d := d) (L := L) p i ∅) ∧
  ∀ (x s : Torus d L) (θ : ℝ),
    let E := fun U => along p i ∅ x s U θ
    sRFinite E ∧ sRPair E

def sRJets (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (i : System) : Prop :=
  ∀ (n : ℕ) (x s : Torus d L), 1 ≤ n → s ≠ 0 → ∀ U : Test d L, First n U →
    let f := along p i ∅ x s U
    (∀ j : ℕ, ContDiffOn ℝ j f (Icc 0 1)) ∧
    ∀ m : ℕ, 4 ≤ m →
      (∀ j < 2*m, |iteratedDerivWithin j f (Icc 0 1) 0| ≤
        wordCost C n m * expect p i ∅ (fun σ => |U σ|)) ∧
      (UnitTest U → ∀ θ ∈ Icc (0:ℝ) 1, |iteratedDerivWithin (2*m) f (Icc 0 1) θ| ≤
        wordCost C n m * rowMoment p i m s)

def sRLinear (p : Parameters) (d : Dim) (L : Side) (i : System) : Prop :=
  ∀ (m n : ℕ) (x s : Torus d L), 4 ≤ m → 1 ≤ n → s ≠ 0 →
    ∀ U : Torus d L → Test d L, (∀ z, First n (U z)) →
      taylorTail p i m x s (fun σ => ∑ z, U z σ) = ∑ z, taylorTail p i m x s (U z)

def sRHits (n k : ℕ) (B : Finset (Torus d L)) : Spatial.Field d L :=
  fun σ x => hits n k (shiftPins x B) σ

def sRTranspose (M : Mat d L) : Mat d L := fun x y => M y x

def sRChainTools (p : Parameters) (d : Dim) (L : Side) (i : System) : Prop :=
  (∀ (F : Form d L) (n R : ℕ), F.Small n R →
    FieldFirst n F.value ∧ ∀ σ x, |F.value σ x| ≤ 1) ∧
  (∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L), oriented N m n v R b s →
    (∀ x y, First n (fun σ => matrix N.chain σ false x y)) ∧
    ∀ σ, OpBound (matrix N.chain σ) (2 * w d (len N.chain)) ∧
      OpBound (column N.chain b s σ) (3 * w d (len N.chain)) ∧
      RowBound (column N.chain b s σ) (3 * wRow d (len N.chain))) ∧
  (∀ (M : Mat d L) (a : ℝ), OpBound M a → OpBound (sRTranspose M) a) ∧
  ∀ (n : ℕ) (U V : Spatial.Field d L) (a : ℝ), FieldFirst n U → FieldFirst n V → 0 ≤ a →
    (∀ σ, sizeSq (U σ) ≤ a^2 * sizeSq (V σ)) → rms p i U ≤ a * rms p i V

def sRSinglePin (p : Parameters) (C : ℝ) (A : ℕ) (d : Dim) (L : Side) (i : System) : Prop :=
  ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L)
    (B : Finset (Torus d L)) (F : Form d L), orientedPin N A m n v R b s B F →
    ∀ k, pinTail p i B n m N F b s k ≤
      bin n k * wordCost C (n+k) m * (1 + 3 * (R:ℝ))^m *
        (hMoment p d L i m * (8 * eta d * rms p i (sRHits n k B)))

end Parisi
