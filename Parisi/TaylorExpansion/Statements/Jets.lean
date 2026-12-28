module
public import Parisi.TaylorExpansion.Statements.Base

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Set

variable {d : Dim} {L : Side}

abbrev TayJRows := List (ℝ × (ℕ × ℕ))

def tayJRows (t : ℝ) (n : ℕ) : TayJRows :=
  ((Finset.range n).toList.flatMap fun b =>
    (Finset.range b).toList.map fun a => (t, a, b)) ++
  ((Finset.range n).toList.map fun a => (-t * n, a, n)) ++
  [(t * ((n+1).choose 2 : ℝ), n, n+1)]

def tayJPush (A : TayJRows) (V : TayWords) : TayWords :=
  A.flatMap fun a => V.map fun v => (a.1 * v.1, a.2 :: v.2)

def tayJOrders (t : ℝ) : ℕ → ℕ → TayWords
  | 0, _ => [(1, [])]
  | j+1, n => tayJPush (tayJRows t n) (tayJOrders t j (n+2))

def tayJPrice (t : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | j+1, n => (2*t*(n:ℝ)^2) * tayJPrice t j (n+2)

def tayJPower (t : ℝ) (x s : Torus d L) : ℕ → ℕ → Test d L
  | 0, _ => fun _ => 1
  | j+1, n => fun σ => (t * score n x s σ) * tayJPower t x s j (n+2) σ

def tayJShape (j r : ℕ) (V : TayWords) : Prop :=
  ∀ v ∈ V, v.2.length = j ∧ ∀ a ∈ v.2, a.1 < r ∧ a.2 < r ∧ a.1 ≠ a.2

def tayJJoin (m : ℕ) (V : ℕ → TayWords) : TayWords :=
  (Finset.range (2*m-1)).toList.flatMap fun l =>
    (V (l+1)).map fun a => (a.1 / (l+1).factorial, a.2)

def tayJRepresents (t : ℝ) (n m : ℕ) (W : TayWords) : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (σ : Config d L),
    tayPoly W x s σ = ∑ l ∈ Finset.range (2*m-1),
      tayJPower t x s (l+1) n σ / (l+1).factorial

def TayJRowLabelsStatement : Prop :=
  ∀ (t : ℝ) (n : ℕ), ∀ a ∈ tayJRows t n,
    a.2.1 < n+2 ∧ a.2.2 < n+2 ∧ a.2.1 ≠ a.2.2

def TayJRowMassStatement : Prop :=
  ∀ t : ℝ, 0 < t → ∀ n : ℕ, 1 ≤ n → mass (tayJRows t n) = 2*t*(n:ℝ)^2

def TayJRowValueStatement : Prop :=
  ∀ (t : ℝ) (n : ℕ) (d : Dim) (L : Side) (x s : Torus d L) (σ : Config d L),
    evalList (tayJRows t n) (fun a => pairScore x s σ a.1 a.2) = t * score n x s σ

def TayJPushLabelsStatement : Prop :=
  ∀ (j n : ℕ) (A : TayJRows) (V : TayWords),
    (∀ a ∈ A, a.2.1 < n+2 ∧ a.2.2 < n+2 ∧ a.2.1 ≠ a.2.2) →
    tayJShape j (n+2+2*j) V → tayJShape (j+1) (n+2*(j+1)) (tayJPush A V)

def TayJPushMassStatement : Prop :=
  ∀ (A : TayJRows) (V : TayWords), mass (tayJPush A V) = mass A * mass V

def TayJPushValueStatement : Prop :=
  ∀ (A : TayJRows) (V : TayWords) (d : Dim) (L : Side) (x s : Torus d L) (σ : Config d L),
    tayPoly (tayJPush A V) x s σ =
      evalList A (fun a => pairScore x s σ a.1 a.2) * tayPoly V x s σ

def TayJOrdersStatement : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ j n : ℕ, 1 ≤ n →
    tayJShape j (n+2*j) (tayJOrders t j n) ∧
    mass (tayJOrders t j n) = tayJPrice t j n ∧
    ∀ (d : Dim) (L : Side) (x s : Torus d L) (σ : Config d L),
      tayPoly (tayJOrders t j n) x s σ = tayJPower t x s j n σ

def TayJJoinLabelsStatement : Prop :=
  ∀ (n m : ℕ) (V : ℕ → TayWords), (∀ j, tayJShape j (n+2*j) (V j)) →
    ∀ a ∈ tayJJoin m V, 0 < a.2.length ∧ a.2.length < 2*m ∧
      ∀ z ∈ a.2, z.1 < n+4*m ∧ z.2 < n+4*m ∧ z.1 ≠ z.2

def TayJJoinMassStatement : Prop :=
  ∀ (m : ℕ) (V : ℕ → TayWords), mass (tayJJoin m V) =
    ∑ l ∈ Finset.range (2*m-1), mass (V (l+1)) / (l+1).factorial

def TayJJoinValueStatement : Prop :=
  ∀ (m : ℕ) (V : ℕ → TayWords) (d : Dim) (L : Side) (x s : Torus d L) (σ : Config d L),
    tayPoly (tayJJoin m V) x s σ =
      ∑ l ∈ Finset.range (2*m-1), tayPoly (V (l+1)) x s σ / (l+1).factorial

def tayJC (t : ℝ) : ℝ := 4 * (1 + 2*t)

def tayJH (t : ℝ) (n m : ℕ) : ℝ := (tayJC t * (n+m : ℕ))^2

def TayJEnvelopeStatement : Prop :=
  ∀ t : ℝ, 0 < t → 1 ≤ tayJC t ∧ ∀ m n : ℕ, 4 ≤ m → 1 ≤ n →
    (2*m : ℕ) ≤ tayJH t n m ∧
    ∀ r : ℕ, r ≤ n+4*m → 2*t*(r:ℝ)^2 ≤ tayJH t n m

def TayJProductBoundStatement : Prop :=
  ∀ (t H : ℝ) (r : ℕ), 0 < t → 0 ≤ H → (∀ a : ℕ, a ≤ r → 2*t*(a:ℝ)^2 ≤ H) →
    ∀ j n : ℕ, n + 2*j ≤ r → tayJPrice t j n ≤ H^j

def TayJPriceSumStatement : Prop :=
  ∀ (C : ℝ) (m n : ℕ) (f : ℕ → ℝ), 4 ≤ m →
    let H := (C * (n+m : ℕ))^2
    (2*m : ℕ) ≤ H → (∀ j, j < 2*m → f j ≤ H^j) →
      (∑ l ∈ Finset.range (2*m-1), f (l+1) / (l+1).factorial) ≤ wordCost C n m

def TayJListStatement : Prop :=
  ∀ t : ℝ, 0 < t → ∃ C : ℝ, 1 ≤ C ∧ ∀ m n : ℕ, 4 ≤ m → 1 ≤ n →
    ∃ W : TayWords, tayWordsOK C n m W ∧ tayJRepresents t n m W

def tayJJet (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2*m), iteratedDerivWithin j f (Icc 0 1) 0 / j.factorial

def TayJScoreFirstStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (x s : Torus d L) (U : Test d L), First n U →
    First (n+2) (fun σ => U σ * score n x s σ)

def TayJDerivStepStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (c : ℝ), scoreFacts p c d L →
    ∀ (i : System) (B : Finset (Torus d L)) (x s : Torus d L), s ≠ 0 →
      ∀ (n : ℕ) (U : Test d L), 1 ≤ n → First n U → ∀ j : ℕ,
        iteratedDerivWithin (j+1) (along p i B x s U) (Icc 0 1) 0 =
          p.t * iteratedDerivWithin j
            (along p i B x s (fun σ => U σ * score n x s σ)) (Icc 0 1) 0

def TayJScaleStepStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), tayLinear p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (x s : Torus d L) (n j : ℕ) (U : Test d L),
      First (n+2+2*j) (fun σ => U σ * score n x s σ * tayJPower p.t x s j (n+2) σ) →
      First (n+2*(j+1)) (fun σ => U σ * tayJPower p.t x s (j+1) n σ) ∧
      p.t * expect p i B (fun σ => U σ * score n x s σ * tayJPower p.t x s j (n+2) σ) =
        expect p i B (fun σ => U σ * tayJPower p.t x s (j+1) n σ)

def TayJDerivativesStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (c : ℝ), scoreFacts p c d L → tayLinear p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (x s : Torus d L), s ≠ 0 →
      ∀ (j n : ℕ) (U : Test d L), 1 ≤ n → First n U →
        First (n+2*j) (fun σ => U σ * tayJPower p.t x s j n σ) ∧
        iteratedDerivWithin j (along p i B x s U) (Icc 0 1) 0 =
          expect p i B (fun σ => U σ * tayJPower p.t x s j n σ)

def TayJMeanSumStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), tayLinear p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (x s : Torus d L) (m n : ℕ) (W : TayWords),
      4 ≤ m → tayJRepresents p.t n m W → ∀ U : Test d L,
      (∀ j, First (n+2*j) (fun σ => U σ * tayJPower p.t x s j n σ)) →
      (∑ j ∈ Finset.range (2*m),
        expect p i B (fun σ => U σ * tayJPower p.t x s j n σ) / j.factorial) =
      expect p i B U + expect p i B (fun σ => U σ * tayPoly W x s σ)

def TayJPolynomialStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (c : ℝ), scoreFacts p c d L → tayLinear p d L →
    ∀ (m n : ℕ) (W : TayWords), 4 ≤ m → 1 ≤ n → tayJRepresents p.t n m W →
    ∀ (i : System) (B : Finset (Torus d L)) (x s : Torus d L), s ≠ 0 →
      ∀ U : Test d L, First n U → tayJJet m (along p i B x s U) =
        expect p i B U + expect p i B (fun σ => U σ * tayPoly W x s σ)

def TayJSubtractStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), tayLinear p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (x s : Torus d L) (n : ℕ) (U : Test d L),
      First n U → expect p i B (fun σ => U σ - swapTest x (x+s) U σ) =
        expect p i B U - expect p i B (swapTest x (x+s) U)

def TayJSeriesStatement : Prop :=
  ∀ (m : ℕ) (b : ℕ → ℝ) (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ),
    HasSum (fun k => b k * g k 1) (f 1) →
    (∀ j : ℕ, HasSum (fun k => b k * iteratedDerivWithin j (g k) (Icc 0 1) 0)
      (iteratedDerivWithin j f (Icc 0 1) 0)) →
    HasSum (fun k => b k * (g k 1 - tayJJet m (g k))) (f 1 - tayJJet m f)

def TayJTailStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (q : ℝ) (i : System)
    (B : Finset (Torus d L)), pinLaw p q i B →
    ∀ (m n : ℕ) (x s : Torus d L), 1 ≤ n → s ≠ 0 → ∀ U : Test d L, First n U →
      HasSum (fun k => bin n k * taylorTail p i m x s (fun σ => hits n k B σ * U σ))
        (along p i B x s U 1 - tayJJet m (along p i B x s U))

def TayJEndpointStatement : Prop :=
  ∀ (p : Parameters) (m n : ℕ) (W : TayWords), 4 ≤ m → 1 ≤ n →
    tayJRepresents p.t n m W → ∀ (d : Dim) (L : Side) (c q : ℝ),
      scoreFacts p c d L → (∀ (i : System) (B : Finset (Torus d L)), pinLaw p q i B) →
      tayLinear p d L → tayEndpoint p d L n m W

end Parisi
