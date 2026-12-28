module
public import Parisi.StarGeometry.Statements.Sampling
public import Parisi.StarGeometry.Statements.Rates

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def sgNeighbors (d : Dim) (L : Side) : Finset (Torus d L) :=
  (neighbors (0 : Torus d L)).val ∪ (neighbors (unit d L)).val

def sgWeight (z : Torus d L) : ℝ := torusK d L 0 z - torusK d L (unit d L) z

def sgWords (d : Dim) (L : Side) (k : ℕ) : Finset (Fin k → Torus d L) :=
  Fintype.piFinset (fun _ : Fin k => sgNeighbors d L)

def sgCoeff {k : ℕ} (f : Fin k → Torus d L) : ℝ := ∏ i, sgWeight (f i)

def sgPair (T : Finset (Torus d L)) : Test d L :=
  fun σ => character T (σ 1) * character T (σ 0)

def sgTarget (B : Finset (Torus d L)) (k : ℕ) (T : Finset (Torus d L)) : Prop :=
  T ⊆ sgNeighbors d L ∧ Disjoint T B ∧ T.card ≤ k

def sgToggle (B T : Finset (Torus d L)) (z : Torus d L) : Finset (Torus d L) :=
  if z ∈ B then T else if z ∈ T then T.erase z else insert z T

def sgParity (B : Finset (Torus d L)) : (k : ℕ) → (Fin k → Torus d L) → Finset (Torus d L)
  | 0, _ => ∅
  | k+1, f => sgToggle B (sgParity B k (fun i => f i.succ)) (f 0)

def sgKSumStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (x : Torus d L),
    (∑ z, torusK d L x z) = 1

def sgWeightMassStatement : Prop :=
  ∀ (d : Dim) (L : Side), (∀ x, (∑ z, torusK d L x z) = 1) →
    (∑ z ∈ sgNeighbors d L, |sgWeight z|) ≤ 2

def sgGradRowStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (σ : Config d L),
    grad d L σ 0 = ∑ z ∈ sgNeighbors d L, sgWeight z * u σ 0 1 z

def sgWordMassStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : ℕ), (∑ z ∈ sgNeighbors d L, |sgWeight z|) ≤ 2 →
    (∑ f ∈ sgWords d L k, |sgCoeff f|) ≤ (2:ℝ)^k

def sgDistributeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : ℕ) (σ : Config d L),
    (∑ z ∈ sgNeighbors d L, sgWeight z * u σ 0 1 z)^k =
      ∑ f ∈ sgWords d L k, sgCoeff f * ∏ i, u σ 0 1 (f i)

def sgToggleSizeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B T : Finset (Torus d L)) (k : ℕ) (z : Torus d L),
    sgTarget B k T → z ∈ sgNeighbors d L → sgTarget B (k+1) (sgToggle B T z)

def sgToggleValueStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B T : Finset (Torus d L)) (z : Torus d L) (σ : Config d L),
    sgPinned B σ → u σ 0 1 z * sgPair T σ = sgPair (sgToggle B T z) σ

def sgParityStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ) (f : Fin k → Torus d L),
    (∀ i, f i ∈ sgNeighbors d L) →
    sgTarget B k (sgParity B k f) ∧
      ∀ σ, sgPinned B σ → (∏ i, u σ 0 1 (f i)) = sgPair (sgParity B k f) σ

def sgPowerStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ),
    (∑ f ∈ sgWords d L k, |sgCoeff f|) ≤ (2:ℝ)^k ∧
    (∀ f ∈ sgWords d L k, sgTarget B k (sgParity B k f)) ∧
    (∀ σ, sgPinned B σ → (grad d L σ 0)^k =
      ∑ f ∈ sgWords d L k, sgCoeff f * sgPair (sgParity B k f) σ)

def sgAnchorsStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side),
    let S : Finset (Torus d L) := {0, unit d L}
    (∀ x ∈ S, x ≠ 0 → torusDist 0 x = 1) ∧
    (∀ z ∈ sgNeighbors d L, ∃ x ∈ S, torusDist x z = 1)

def sgPairBlockStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (B T : Finset (Torus d L)),
    0 ∈ B → unit d L ∈ B → T ⊆ sgNeighbors d L → Disjoint T B →
    Blocks B (fun _ : Fin 1 => {0, unit d L}) (fun _ => T)

def sgPairRateStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side)
    (B T : Finset (Torus d L)) (k : ℕ), 0 < C → 0 ∈ B → unit d L ∈ B →
    productTransfer p C B → sgTarget B k T →
    |expect p .original B (sgPair T) - expect p .auxiliary B (sgPair T)| ≤
      sgRate C (Real.log d.val) B.card k

def sgSlotsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : ℕ) (T : Finset (Torus d L)),
    First 2 (fun σ => (grad d L σ 0)^k) ∧ First 2 (sgPair T)

def sgMomentRawStatement : Prop :=
  GeometryStatement → ReplicasStatement →
  ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (B : Finset (Torus d L)) (j : ℕ),
    0 < C → 0 ∈ B → unit d L ∈ B → productTransfer p C B →
    evenDiff p B j ≤ (2:ℝ)^(2*j) * sgRate C (Real.log d.val) B.card (2*j:ℕ)

end Parisi
