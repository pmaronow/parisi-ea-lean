module
public import Parisi.StarGeometry.Statements.Sampling
public import Parisi.StarGeometry.Statements.Rates

@[expose] public section
noncomputable section
open scoped Classical
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side} {m : ℕ}

def sgRestrict (m : ℕ) (W : Finset (Torus d L)) (σ : Config d L) : Fin m → Spin W :=
  fun j z => σ j.val z.val

def sgExtend (m : ℕ) (W : Finset (Torus d L)) (x : Fin m → Spin W) : Config d L :=
  fill m (fun j z => if h : z ∈ W then x j ⟨z,h⟩ else true)

def sgMasks (m : ℕ) (W : Finset (Torus d L)) : Finset (Fin m → Finset (Torus d L)) :=
  Fintype.piFinset (fun _ : Fin m => W.powerset)

def sgWalsh (T : Fin m → Finset (Torus d L)) : Test d L :=
  fun σ => ∏ j, character (T j) (σ j.val)

def sgHat (W : Finset (Torus d L)) (F : Test d L) (T : Fin m → Finset (Torus d L)) : ℝ :=
  (∑ x : Fin m → Spin W, F (sgExtend m W x) * sgWalsh T (sgExtend m W x)) /
    (2:ℝ)^(m * W.card)

def sgExtendStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (W : Finset (Torus d L)),
    (∀ x, sgRestrict m W (sgExtend m W x) = x) ∧
    ∀ F : Test d L, AtSites m W F →
      First m F ∧ ∀ σ, F (sgExtend m W (sgRestrict m W σ)) = F σ

def sgCountsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (W : Finset (Torus d L)),
    Fintype.card (Fin m → Spin W) = 2^(m * W.card) ∧
      (sgMasks m W).card = 2^(m * W.card)

def sgWalshTestStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (T : Fin m → Finset (Torus d L)),
    First m (sgWalsh T) ∧ ∀ σ, |sgWalsh T σ| = 1

def sgSliceStatement : Prop :=
  ∀ (d : Dim) (L : Side) (W : Finset (Torus d L)) (s t : Spin (Torus d L)),
    (∑ A ∈ W.powerset, character A s * character A t) =
      if ∀ z ∈ W, s z = t z then (2:ℝ)^W.card else 0

def sgTensorStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (W : Finset (Torus d L)) (σ τ : Config d L),
    (∑ T ∈ sgMasks m W, sgWalsh T σ * sgWalsh T τ) =
      ∏ j : Fin m, ∑ A ∈ W.powerset, character A (σ j.val) * character A (τ j.val)

def sgDeltaStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (W : Finset (Torus d L)) (σ τ : Config d L),
    (∏ j : Fin m, if ∀ z ∈ W, σ j.val z = τ j.val z then (2:ℝ)^W.card else 0) =
      if sgRestrict m W σ = sgRestrict m W τ then (2:ℝ)^(m * W.card) else 0

def sgWalshKernelStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (W : Finset (Torus d L)) (x : Fin m → Spin W) (σ : Config d L),
    (∑ T ∈ sgMasks m W, sgWalsh T (sgExtend m W x) * sgWalsh T σ) =
      if x = sgRestrict m W σ then (2:ℝ)^(m * W.card) else 0

def sgInversionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (W : Finset (Torus d L)) (F : Test d L) (σ : Config d L),
    F (sgExtend m W (sgRestrict m W σ)) = F σ →
    (∀ x : Fin m → Spin W,
      (∑ T ∈ sgMasks m W, sgWalsh T (sgExtend m W x) * sgWalsh T σ) =
        if x = sgRestrict m W σ then (2:ℝ)^(m * W.card) else 0) →
    F σ = ∑ T ∈ sgMasks m W, sgHat W F T * sgWalsh T σ

def sgHatBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (W : Finset (Torus d L)) (F : Test d L)
    (T : Fin m → Finset (Torus d L)), UnitTest F →
    Fintype.card (Fin m → Spin W) = 2^(m * W.card) →
    (∀ σ, |sgWalsh T σ| = 1) → |sgHat W F T| ≤ 1

def sgWalshExpansionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (W : Finset (Torus d L)) (F : Test d L),
    UnitTest F → AtSites m W F →
    First m F ∧ (∀ T ∈ sgMasks m W, First m (sgWalsh T)) ∧
    (∀ σ, F σ = ∑ T ∈ sgMasks m W, sgHat W F T * sgWalsh T σ) ∧
    (∑ T ∈ sgMasks m W, |sgHat W F T|) ≤ (2:ℝ)^(m * W.card)

def sgChargeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (W : Finset (Torus d L)) (T : Fin m → Finset (Torus d L)),
    T ∈ sgMasks m W →
    (∀ j, T j ⊆ W) ∧ (∑ j, ((T j).card:ℝ)) ≤ ((m * W.card : ℕ):ℝ)

def sgMaskRateStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (m n : ℕ)
    (B W : Finset (Torus d L)) (S : Fin m → Finset (Torus d L)),
    0 < C → starFootprint m n B W →
    (∀ T : Fin m → Finset (Torus d L), (∀ j, T j ⊆ W) → Blocks B S T) →
    productTransfer p C B → ∀ T ∈ sgMasks m W,
      |expect p .original B (sgWalsh T) - expect p .auxiliary B (sgWalsh T)| ≤
        sgRate C (Real.log d.val) (starBudget m n) (m*n:ℕ)

def sgReferenceRawStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (m n : ℕ)
    (B W : Finset (Torus d L)) (S : Fin m → Finset (Torus d L)),
    0 < C → starFootprint m n B W →
    (∀ T : Fin m → Finset (Torus d L), (∀ j, T j ⊆ W) → Blocks B S T) →
    productTransfer p C B →
    referenceBound p m B W
      ((2:ℝ)^(m*n) * sgRate C (Real.log d.val) (starBudget m n) (m*n:ℕ))

end Parisi
