module
public import Parisi.Factor.Statements.Field
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

abbrev FaSigns (n : ℕ) (V : Type) := Pairs n × V → Bool

def faChoose (r : ℝ) : Bool := decide (0 ≤ r)

variable {V : Type} {n : ℕ} [Fintype V]

def faBlock (K : Profile V) (v : FaSigns n V) (i : V) (m : Pairs n) : ℝ :=
  ∑ j, K i j * sign (v (m,j))

def faCoeff (K : Profile V) (F : Test n) (θ : Spin V) (v : FaSigns n V) (i : V) : ℝ :=
  sign (θ i) * F (faBlock K v i)

def faHeight (K : Profile V) (A : ℝ) (v : FaSigns n V) (r : Pairs n × V) : ℝ :=
  A * faBlock K v r.2 r.1

def faPeak [DecidableEq V] (P : Law (Noise V)) (a : FaSigns n V → V → ℝ) (W : Noise V → V → ℝ)
    (x : Noise V) : ℝ :=
  maxVal (fun v => lin (a v) (W x) - ∫ z, lin (a v) (W z) ∂P.toMeasure)

def faGaussianPeak [DecidableEq V] (n : ℕ) (K : Profile V) (A : ℝ) (g : Pairs n × V → ℝ) : ℝ :=
  maxVal (fun v : FaSigns n V => lin (faHeight K A v) g)

def faMetricStatement : Prop :=
  ∀ (V : Type) [Fintype V] (n : ℕ) (K : Profile V) (F : Test n) (L : ℝ)
      (θ : Spin V) (v w : FaSigns n V), lip L F →
    sqNorm (faCoeff K F θ v - faCoeff K F θ w) ≤
      L^2 * ∑ i, sqNorm (faBlock K v i - faBlock K w i)

def faHeightSqStatement : Prop :=
  ∀ (V : Type) [Fintype V] (n : ℕ) (K : Profile V) (A : ℝ) (v w : FaSigns n V),
    sqNorm (faHeight K A v - faHeight K A w) =
      A^2 * ∑ i, sqNorm (faBlock K v i - faBlock K w i)

def faDotStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s : ℝ) (W : Noise V → V → ℝ),
    faVecLip s W → ∀ (a : V → ℝ) (x y : Noise V),
    (lin a (W x) - lin a (W y))^2 ≤ (s^2 * sqNorm a) * sqNorm (x-y)

def faScoreLipStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s : ℝ) (W : Noise V → V → ℝ),
    faVecLip s W → ∀ a : V → ℝ, ∃ R, 0 ≤ R ∧ lip R (fun x => lin a (W x))

def faScaledMetricStatement : Prop :=
  ∀ (V : Type) [Fintype V] (n : ℕ) (K : Profile V) (F : Test n) (s L : ℝ)
      (θ : Spin V) (v w : FaSigns n V), lip L F →
    s^2 * sqNorm (faCoeff K F θ v - faCoeff K F θ w) ≤
      sqNorm (faHeight K (s*L) v - faHeight K (s*L) w)

def faIncrementStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (K : Profile V) (F : Test n)
    (s L : ℝ) (θ : Spin V) (W : Noise V → V → ℝ), lip L F → faVecLip s W →
    ∀ (v w : FaSigns n V) (x y : Noise V),
      ((lin (faCoeff K F θ v) (W x) - lin (faCoeff K F θ w) (W x)) -
       (lin (faCoeff K F θ v) (W y) - lin (faCoeff K F θ w) (W y))) ^ 2 ≤
        sqNorm (faHeight K (s*L) v - faHeight K (s*L) w) * sqNorm (x-y)

def faMaxBound (D : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (K : Profile V) (F : Test n)
    (s L : ℝ) (θ : Spin V) (W : Noise V → V → ℝ) (P : Law (Noise V)),
    strongLaw 1 P → lip L F → faVecLip s W →
    Integrable (faPeak P (faCoeff K F θ) W) P.toMeasure ∧
    (∫ x, faPeak P (faCoeff K F θ) W x ∂P.toMeasure) ≤
      D * ∫ g, faGaussianPeak n K (s*L) g ∂(iid (Pairs n × V)).toMeasure

def faCompareStatement : Prop :=
  MaximaStatement → ∃ D : ℝ, 0 < D ∧ faMaxBound D

end Parisi
