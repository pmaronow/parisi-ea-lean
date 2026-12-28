module
public import Parisi.PinSeries.Statements.Basics
public import Parisi.PinSeries.Statements.Heat

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Parisi
open Spatial Contracts Local

variable {d : Dim} {L : Side} {I J : Type} [Fintype I] [Fintype J]

abbrev PsSpin (d : Dim) (L : Side) := Spin (Torus d L)
abbrev PsLaw (d : Dim) (L : Side) := Law (PsSpin d L)
abbrev PsRows (d : Dim) (L : Side) (I J : Type) := PsSpin d L × J → I → ℝ

def psRead (B : Finset (Torus d L)) (q : ℝ) (U : Test d L) (G : PsLaw d L) : ℝ :=
  Real.rpow (G.toMeasure.real (pinEvent B)) (-q) * psEval G U

def psH (A : PsRows d L I J) (w : J → ℝ) (z : I → ℝ) (σ : PsSpin d L) : ℝ :=
  Real.log (psZ (fun l => A (σ,l)) w z)

def psG (A : PsRows d L I J) (w : J → ℝ) (z : I → ℝ) : PsLaw d L :=
  boltzmann (psH A w z)

def psWeights (d : Dim) (L : Side) (w : J → ℝ) (h : PsSpin d L × J) : ℝ := w h.2

def psPinned (B : Finset (Torus d L)) (w : J → ℝ) (h : PsSpin d L × J) : ℝ :=
  if h.1 ∈ pinEvent B then w h.2 else 0

def psBlock (A : PsRows d L I J) (w : J → ℝ) (B : Finset (Torus d L))
    (q : ℝ) {n : ℕ} (v : Fin n → PsSpin d L) (l : Fin n → J) :
    PsBlock I (PsSpin d L × J) :=
  ⟨A, psWeights d L w, psPinned B w, fun j => ∑ r, A (v r, l r) j, q - n, -q⟩

def psFactor (n : ℕ) (q D : ℝ) : ℝ := 10 * (max (n:ℝ) q + 1)^2 * D

def PsBaseWeightsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (J : Type) [Fintype J] (w : J → ℝ),
    psBase w → ∀ B : Finset (Torus d L), psBase (psWeights d L w) ∧ psBase (psPinned B w)

def PsPinRatioStatement : Prop :=
  SpinKernelStatement → PsZPositiveStatement → PsBaseWeightsStatement →
    ∀ (d : Dim) (L : Side) (I J : Type) [Fintype I] [Fintype J]
      (A : PsRows d L I J) (w : J → ℝ) (B : Finset (Torus d L)), psBase w → ∀ z,
        ((psG A w z).toMeasure.real (pinEvent B) =
          psZ A (psPinned B w) z / psZ A (psWeights d L w) z) ∧
        ∀ σ, (psG A w z).toMeasure.real {σ} =
          psZ (fun l => A (σ,l)) w z / psZ A (psWeights d L w) z

def PsProductBlockStatement : Prop :=
  PsZPositiveStatement → PsBaseWeightsStatement →
    ∀ (d : Dim) (L : Side) (I J : Type) [Fintype I] [Fintype J]
      (A : PsRows d L I J) (w : J → ℝ) (B : Finset (Torus d L)), psBase w →
      ∀ (n : ℕ) (q : ℝ) (v : Fin n → PsSpin d L) (z : I → ℝ),
        let Z := psZ A (psWeights d L w) z
        let P := psZ A (psPinned B w) z
        Real.rpow (P / Z) (-q) * (∏ r, psZ (fun l => A (v r,l)) w z / Z) =
          ∑ l : Fin n → J, (∏ r, w (l r)) * (psBlock A w B q v l).f z

def PsReadSumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (I J : Type) [Fintype I] [Fintype J]
    (A : PsRows d L I J) (w : J → ℝ) (B : Finset (Torus d L)), psBase w →
    ∀ (n : ℕ) (q : ℝ) (U : Test d L), First n U → ∀ z,
      psRead B q U (psG A w z) =
        ∑ v : Fin n → PsSpin d L, ∑ l : Fin n → J,
          (U (fill n v) * ∏ r, w (l r)) * (psBlock A w B q v l).f z

def PsReadRuleStatement : Prop :=
  SpinKernelStatement → PsTupleStatement → PsZPositiveStatement → PsBaseWeightsStatement →
    PsPinRatioStatement → PsProductBlockStatement → PsReadSumStatement

def PsTupleControlStatement : Prop :=
  ∀ (d : Dim) (L : Side) (I J : Type) [Fintype I] [Fintype J]
    (A : PsRows d L I J) (w : J → ℝ) (B : Finset (Torus d L)) (M : Finset I) (D : ℝ),
    0 ≤ D → (∀ h, psEnergy M (A h) ≤ D) →
    ∀ (n : ℕ) (q : ℝ), 0 ≤ q →
    ∀ (v : Fin n → PsSpin d L) (l : Fin n → J),
      (psBlock A w B q v l).control M (max (n:ℝ) q + 1) D

def PsCompareSumStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J]
    (M : Finset I) (c : ℝ) (f : J → (I → ℝ) → ℝ) (a : J → ℝ),
    (∀ j, 0 ≤ a j) → (∀ j, psCompare (iid I).toMeasure (f j) M c) →
    psCompare (iid I).toMeasure (fun z => ∑ j, a j * f j z) M c

def PsReadComparisonStatement : Prop :=
  ∀ (d : Dim) (L : Side) (I J : Type) [Fintype I] [DecidableEq I] [Fintype J]
    (A : PsRows d L I J) (w : J → ℝ) (B : Finset (Torus d L)) (M : Finset I) (D : ℝ),
    psBase w → 0 ≤ D → (∀ h, psEnergy M (A h) ≤ D) →
    ∀ (n : ℕ) (U : Test d L), First n U → (∀ σ, 0 ≤ U σ) → ∀ q : ℝ, 0 ≤ q →
      psCompare (iid I).toMeasure (fun z => psRead B q U (psG A w z)) M (psFactor n q D)

def PsZeroSpinStatement : Prop :=
  SpinKernelStatement → ∀ (d : Dim) (L : Side) (B : Finset (Torus d L))
    (H : PsSpin d L → ℝ), (∀ σ τ, (∀ x ∉ B, σ x = τ x) → H σ = H τ) →
    (boltzmann H).toMeasure.real (pinEvent B) = ((2:ℝ)^B.card)⁻¹ ∧
    ∀ f : PsSpin d L → ℝ, (∀ σ τ, (∀ x ∉ B, σ x = τ x) → f σ = f τ) →
      (∑ σ, (pinned (boltzmann H) B).toMeasure.real {σ} * f σ) =
      ∑ σ, (boltzmann H).toMeasure.real {σ} * f σ

def PsZeroReplicaStatement : Prop :=
  PsTupleStatement → ∀ (d : Dim) (L : Side) (B : Finset (Torus d L))
    (G : PsLaw d L),
    (∀ f : PsSpin d L → ℝ, (∀ σ τ, (∀ x ∉ B, σ x = τ x) → f σ = f τ) →
      (∑ σ, (pinned G B).toMeasure.real {σ} * f σ) = ∑ σ, G.toMeasure.real {σ} * f σ) →
    ∀ (n : ℕ) (U : Test d L), eligible n U B → psEval (pinned G B) U = psEval G U

def psExteriorRows (A : PsRows d L I J) (M : Finset I) (B : Finset (Torus d L)) : Prop :=
  ∀ (σ τ : PsSpin d L), (∀ x ∉ B, σ x = τ x) → ∀ l j, j ∉ M → A (σ,l) j = A (τ,l) j

def PsZeroHamiltonianStatement : Prop :=
  ∀ (d : Dim) (L : Side) (I J : Type) [Fintype I] [DecidableEq I] [Fintype J]
    (A : PsRows d L I J) (w : J → ℝ) (B : Finset (Torus d L)) (M : Finset I),
    psExteriorRows A M B → ∀ (z : I → ℝ) (σ τ : PsSpin d L),
    (∀ x ∉ B, σ x = τ x) →
      psH A w (heatPoint (psStart M) 1 0 z) σ = psH A w (heatPoint (psStart M) 1 0 z) τ

end Parisi
