module
public import Parisi.Local.Profile

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local

def plimUnit : Radius := ⟨1, le_rfl⟩

def plimEnclosureStatement : Prop :=
  (∀ C : Radius, Measurable (enclose C)) ∧
  (∀ x : Signed, clip plimUnit x.val = x) ∧
  ∀ ν : OrderLaw, enclosed plimUnit ν = rpc ν

def plimShiftWeightedStatement : Prop :=
  ∀ (d : Dim) (L : Side),
    (∀ x y z : Torus d L, torusDist (x+z) (y+z) = torusDist x y) →
    ∀ (a x : Torus d L) (σ : ℕ → Spin (Torus d L)) (i j : ℕ),
      weighted (torusK d L x) (fun k y => σ k (a+y)) i j =
      weighted (torusK d L (a+x)) σ i j

def plimShiftWindowStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a x : Torus d L) (σ : ℕ → Spin (Torus d L)),
    window (neighbors x) (fun k y => σ k (a+y)) = window (neighbors (a+x)) σ

def plimExpectation (p : Parameters) {n : ℕ} (F : C(Block 1 n, ℝ))
    (d : Dim) (L : Side) (x : Torus d L) : ℝ :=
  average (finite p d L) (fun σ => F (block n (window (neighbors x) σ)))

def plimCenterStatement : Prop :=
  ∀ (p : Parameters) (n : ℕ) (F : C(Block 1 n, ℝ)) (d : Dim) (L : Side)
    (x y : Torus d L), plimExpectation p F d L x = plimExpectation p F d L y

def plimFullWindowStatement : Prop :=
  ∀ (p : Parameters) (n : ℕ) (F : C(Block 1 n, ℝ)) (d : Dim) (L : Side)
    (x : Torus d L), lawTest F (fullLaw p plimUnit (torusK d L) x) =
      plimExpectation p F d L x

def plimMeanConstStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (f : V → ℝ) (b : ℝ),
    (∀ i, f i = b) → mean f = b

def plimDominationStatement : Prop :=
  ∀ (p : Parameters) (n : ℕ) (F : C(Block 1 n, ℝ)) (d : Dim) (L : Side)
    (x : Torus d L),
    |plimExpectation p F d L x - lawTest F (rpc (parisiMeasure p))| ≤
      mean (fun i =>
        |lawTest F (fullLaw p plimUnit (torusK d L) i) -
          lawTest F (enclosed plimUnit (parisiMeasure p))| +
        |lawTest F (minusLaw p plimUnit (torusK d L) i) -
          lawTest F (enclosed plimUnit (parisiMeasure p))|)

end Parisi
