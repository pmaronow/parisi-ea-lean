module
public import Parisi.Spatial.Fields
public import Parisi.Core.Interface
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Parisi
open Spatial

def lcHighReplicas (p : Parameters) (d : Dim) (L : Side) (i : System)
    (ω : Env d L) : Law (Config d L) :=
  replicas ((auxSpin p (torusK d L) (amp d L i ∅)).conditionPlus ∅ ω)

def LCHighLaw {d : Dim} {L : Side} (p : Parameters) (i : System)
    (μ : Measure (Config d L)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ n (F : Test d L), First n F →
    Integrable F μ ∧ (∀ q : ℝ≥0∞, MemLp F q μ) ∧
      expect p i ∅ F = ∫ σ, F σ ∂μ

def LCHighCylinderStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n : ℕ) (F : Test d L), First n F →
    Measurable F ∧ ∃ C : ℝ, ∀ σ, ‖F σ‖ ≤ C

def LCHighKernelStatement : Prop :=
  Contracts.ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System),
    auxFacts p d L → IsProbabilityMeasure (ambient d L) ∧ Measurable (lcHighReplicas p d L i)

def LCHighBindStatement : Prop :=
  ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure X) (G : X → Law Y),
    IsProbabilityMeasure ν → Measurable G →
    let μ := ν.bind fun ω => (G ω).toMeasure
    IsProbabilityMeasure μ ∧ ∀ F : Y → ℝ, Measurable F → (∃ C : ℝ, ∀ y, ‖F y‖ ≤ C) →
      (∀ ω, Integrable F (G ω).toMeasure) ∧
      Integrable (fun ω => ∫ y, F y ∂(G ω).toMeasure) ν ∧
      Integrable F μ ∧ (∀ q : ℝ≥0∞, MemLp F q μ) ∧
      (∫ ω, ∫ y, F y ∂(G ω).toMeasure ∂ν) = ∫ y, F y ∂μ

def LCHighLawLeavesStatement : Prop :=
  LCHighCylinderStatement ∧ LCHighKernelStatement ∧ LCHighBindStatement

def LCHighLawStatement : Prop :=
  Contracts.ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System),
    auxFacts p d L → ∃ μ : Measure (Config d L), LCHighLaw p i μ

def LCHighActionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (A : Mat d L) (π : Equiv.Perm (Torus d L)),
    (∀ x y, A (π x) (π y) = A x y) →
      ∀ (v : Vec d L) x, act A (v ∘ π) x = act A v (π x)

def LCHighSpinStatement : Prop :=
  ∀ {d : Dim} {L : Side} (σ : Config d L) (a b : ℕ) (x y : Torus d L),
    |u σ a b x - u σ a b y| ≤ 2

def LCHighReflectStatement : Prop :=
  ∀ {d : Dim} {L : Side}, IsProjection (high d L) →
    ∀ A : Torus d L, ∃ π : Equiv.Perm (Torus d L),
      (∀ x, π x = A - x) ∧ (∀ x y, high d L (π x) (π y) = high d L x y) ∧
      (∀ x y, torusK d L (π x) (π y) = torusK d L x y)

def LCHighCommuteStatement : Prop :=
  ∀ {d : Dim} {L : Side} (P : Mat d L), IsProjection P →
    ∀ (s : Torus d L) (v : Vec d L), act P (diff s v) = diff s (act P v)

def LCHighOddStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L →
    ∀ S : Shift d L, IsOdd (S.b + S.b + S.s) S.field

def LCHighAverageStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (S : Shift d L),
    normSq p i (highField S.s S.a S.a') ≤ lengthSq S.s * g p d L i →
    rms p i S.field ≤ Real.sqrt (lengthSq S.s) * Real.sqrt (g p d L i)

def lcHighMatrix {d : Dim} {L : Side} (s : Torus d L) : Mat d L :=
  mul (high d L) (fun x y => torusK d L x y - torusK d L (x+s) y)

def lcHighChange {d : Dim} {L : Side} (F : Field d L) (t x : Torus d L) : Test d L :=
  fun σ => Real.sqrt (∑ y, (F σ x - swapTest y (y+t) (fun τ => F τ x) σ)^2)

def LCHighLinearStatement : Prop :=
  ∀ {d : Dim} {L : Side} (S : Shift d L) (σ : Config d L) (x : Torus d L),
    S.field σ x = ip (lcHighMatrix S.s (x+S.b)) (u σ S.a S.a')

def LCHighSwapStatement : Prop :=
  ∀ {d : Dim} {L : Side} (c v : Vec d L) (x y : Torus d L),
    ip c v - ip c (v ∘ Equiv.swap x y) = (c x - c y) * (v x - v y)

def LCHighSwapSqStatement : Prop :=
  ∀ {d : Dim} {L : Side} (c v : Vec d L) (t : Torus d L) (B : ℝ),
    sizeSq c ≤ (2 * Real.sqrt B)^2 → (∀ x y, |v x - v y| ≤ 2) →
      Real.sqrt (∑ y, ((c y - c (y+t)) * (v y - v (y+t)))^2) ≤ 8 * Real.sqrt B

def LCHighOscFirstStatement : Prop :=
  ∀ {d : Dim} {L : Side} (S : Shift d L) (n : ℕ), S.a < n → S.a' < n →
    ∀ t x, First n (lcHighChange S.field t x)

def LCHighOscMeanStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (μ : Measure (Config d L)),
    LCHighLaw p i μ → ∀ (F : Field d L) (n : ℕ) (B : ℝ),
    (∀ t x, First n (lcHighChange F t x)) →
    (∀ t x σ, lcHighChange F t x σ ≤ B) → osc p i F ≤ B

def LCHighPointStatement : Prop :=
  ∀ {d : Dim} {L : Side} (S : Shift d L), RowBound (lcHighMatrix S.s) (2 * Real.sqrt (rho d L)) →
    ∀ t x σ, lcHighChange S.field t x σ ≤ 8 * Real.sqrt (rho d L)

def LCHighShiftLeavesStatement : Prop :=
  LCHighReflectStatement ∧ LCHighCommuteStatement ∧ LCHighAverageStatement ∧
  LCHighLinearStatement ∧ LCHighSwapStatement ∧ LCHighSwapSqStatement ∧
  LCHighOscFirstStatement ∧ LCHighOscMeanStatement

def LCHighShiftStatement : Prop :=
  Contracts.ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System),
    auxFacts p d L → SpectrumFacts d L → spectralFacts p d L i →
    ∀ (S : Shift d L) (r : Torus d L) (n R : ℕ), S.OK r n R →
      IsOdd r S.field ∧
      rms p i S.field ≤ Real.sqrt (lengthSq S.s) * Real.sqrt (g p d L i) ∧
      osc p i S.field ≤ 8 * Real.sqrt (rho d L)

def lcHighEdge {d : Dim} {L : Side} (x y : Torus d L) : Test d L :=
  fun σ => act (torusK d L) (u σ 0 1) x - act (torusK d L) (u σ 0 1) y

def lcHighRow {d : Dim} {L : Side} (s : Torus d L) : Test d L :=
  fun σ => row s 0 1 σ 0

def lcHighLp {d : Dim} {L : Side} (μ : Measure (Config d L)) (m : ℕ) (F : Test d L) : ℝ :=
  lpNorm F (↑(2*m : ℕ)) μ

def LCHighLpMomentStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (μ : Measure (Config d L)),
    LCHighLaw p i μ → ∀ (F : Test d L) (m : ℕ), First 2 F → 4 ≤ m →
    let a := expect p i ∅ (fun σ => |F σ|^(2*m))
    0 ≤ a ∧ lcHighLp μ m F = Real.rpow a (↑(2*m : ℕ) : ℝ)⁻¹

def LCHighAxisStatement : Prop :=
  Contracts.GeometryStatement → ∀ {d : Dim} {L : Side} (j : Axis d) (b : Bool),
    ∃ π : Equiv.Perm (Torus d L), π 0 = 0 ∧
      π (unit d L) = (if b then -axis j else axis j) ∧
      ∀ x y, torusDist (π x) (π y) = torusDist x y

def LCHighTranslateStatement : Prop :=
  Contracts.GeometryStatement → ∀ {d : Dim} {L : Side} (x y : Torus d L),
    torusDist x y = 1 → ∃ (j : Axis d) (b : Bool),
      ∀ π : Equiv.Perm (Torus d L), π 0 = 0 →
        π (unit d L) = (if b then -axis j else axis j) →
        (∀ u v, torusDist (π u) (π v) = torusDist u v) →
        ∃ τ : Equiv.Perm (Torus d L), τ 0 = x ∧ τ (unit d L) = y ∧
          ∀ u v, torusDist (τ u) (τ v) = torusDist u v

def LCHighPathFirstStatement : Prop :=
  ∀ {d : Dim} {L : Side} (x y : Torus d L),
    First 2 (lcHighEdge x y) ∧ First 2 (lcHighRow x)

def LCHighEdgeExpectStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System), auxFacts p d L →
    ∀ (x y : Torus d L) (π : Equiv.Perm (Torus d L)),
    π 0 = x → π (unit d L) = y → (∀ z w, torusDist (π z) (π w) = torusDist z w) →
    (∀ (v : Vec d L) z, act (torusK d L) (v ∘ π) z = act (torusK d L) v (π z)) →
    First 2 (lcHighEdge 0 (unit d L)) → ∀ m : ℕ,
    expect p i ∅ (fun σ => |lcHighEdge x y σ|^(2*m)) =
      expect p i ∅ (fun σ => |lcHighEdge 0 (unit d L) σ|^(2*m))

def LCHighEdgeNormStatement : Prop :=
  Contracts.GeometryStatement → ∀ {d : Dim} {L : Side} (p : Parameters) (i : System),
    auxFacts p d L → ∀ μ : Measure (Config d L), LCHighLaw p i μ →
    ∀ m : ℕ, 4 ≤ m → ∀ x y : Torus d L, torusDist x y = 1 →
      lcHighLp μ m (lcHighEdge x y) = lcHighLp μ m (lcHighEdge 0 (unit d L))

def LCHighCorrectionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L) (σ : Config d L),
    |u σ 0 1 0 - u σ 0 1 s| ≤ 2 →
    |lcHighRow s σ - lcHighEdge 0 s σ| ≤ 1 / (d.val : ℝ)

def LCHighNearStatement : Prop :=
  ∀ {d : Dim} {L : Side} (μ : Measure (Config d L)), IsProbabilityMeasure μ →
    ∀ (m : ℕ) (F G : Test d L) (b : ℝ), 4 ≤ m → 0 ≤ b →
      MemLp F (↑(2*m : ℕ)) μ → MemLp G (↑(2*m : ℕ)) μ →
      (∀ σ, |F σ - G σ| ≤ b) →
      lcHighLp μ m F ≤ lcHighLp μ m G + b ∧ lcHighLp μ m G ≤ lcHighLp μ m F + b

def LCHighWalkStatement : Prop :=
  Contracts.GeometryStatement → ∀ {d : Dim} {L : Side} (s : Torus d L),
    ∃ z : ℕ → Torus d L, (∀ j < radius s, torusDist (z j) (z (j+1)) = 1) ∧
      lcHighEdge 0 s = ∑ j ∈ Finset.range (radius s), lcHighEdge (z j) (z (j+1))

def LCHighMinkowskiStatement : Prop :=
  ∀ {d : Dim} {L : Side} (μ : Measure (Config d L)) (m h : ℕ) (a : ℝ)
    (F : ℕ → Test d L), 4 ≤ m →
    (∀ j < h, MemLp (F j) (↑(2*m : ℕ)) μ) →
    (∀ j < h, lcHighLp μ m (F j) ≤ a) →
    lcHighLp μ m (∑ j ∈ Finset.range h, F j) ≤ (h : ℝ) * a

def LCHighRowNormStatement : Prop :=
  Contracts.GeometryStatement → ∀ {d : Dim} {L : Side} (p : Parameters) (i : System),
    auxFacts p d L → ∀ μ : Measure (Config d L), LCHighLaw p i μ →
    ∀ (m : ℕ), 4 ≤ m → ∀ s : Torus d L,
      lcHighLp μ m (lcHighRow s) ≤ (radius s : ℝ) *
        (lcHighLp μ m (lcHighRow (unit d L)) + 1 / (d.val : ℝ)) + 1 / (d.val : ℝ)

def LCHighRootStatement : Prop :=
  ∀ (a : ℝ) (m : ℕ), 0 ≤ a → 4 ≤ m →
    (Real.rpow a (↑(2*m : ℕ) : ℝ)⁻¹)^m = Real.sqrt a

def LCHighFinishStatement : Prop :=
  ∀ (d : Dim) (m h : ℕ) (A a : ℝ), 0 ≤ A → 0 ≤ a →
    A ≤ (h : ℝ) * (a + 1 / (d.val : ℝ)) + 1 / (d.val : ℝ) →
    A^m ≤ (2 * (1 + (h : ℝ)))^m * (Real.rpow d.val (-(m : ℝ)) + a^m)

def LCHighPathLeavesStatement : Prop :=
  LCHighLpMomentStatement ∧ LCHighAxisStatement ∧ LCHighTranslateStatement ∧
  LCHighPathFirstStatement ∧ LCHighEdgeExpectStatement ∧ LCHighCorrectionStatement ∧
  LCHighNearStatement ∧ LCHighWalkStatement ∧ LCHighMinkowskiStatement ∧
  LCHighRootStatement ∧ LCHighFinishStatement

def LCHighPathStatement : Prop :=
  Contracts.GeometryStatement → Contracts.ReplicasStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side) (i : System), auxFacts p d L →
    ∀ s : Torus d L, s ≠ 0 → ∀ m : ℕ, 4 ≤ m →
      Real.sqrt (rowMoment p i m s) ≤
        (2 * (1 + (radius s : ℝ)))^m * hMoment p d L i m

def LCHighLeavesStatement : Prop :=
  LCHighLawLeavesStatement ∧ LCHighActionStatement ∧ LCHighSpinStatement ∧
  LCHighShiftLeavesStatement ∧ LCHighPathLeavesStatement

def LCHighStatement : Prop :=
  ∀ p : Parameters, ∀ᶠ d : Dim in atTop, ∀ (L : Side) (i : System), highFacts p i d L

end Parisi
