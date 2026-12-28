module
public import Parisi.Branch.Statements.Site

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local
namespace Branch

def fresh {X : Type} {n : ℕ} (M : X → ℝ) (E : (Fin n → X) → ℂ) (b : Bool)
    (u : Fin (n+1) → X) : ℂ :=
  E (Fin.init u) * (↑(if b then slope M (M (u (Fin.last n))) (Fin.init u) else 1) : ℂ)

def joint {X : Type} [Fintype X] (w : X → ℝ) (n : ℕ) (u : (Fin n → X) × X) : ℝ :=
  mass w u.1 * w u.2

def oldLast {X : Type} {n : ℕ} (v : (Fin n → X) × X) : Fin (n+1) → X :=
  Fin.snoc v.1 v.2

def splitLast {X : Type} [Fintype X] (w : X → ℝ) (n : ℕ) : Prop :=
  (∀ f : (Fin (n+1) → X) → ℂ, cavg (mass w) f = cavg (joint w n) (f ∘ oldLast)) ∧
  (∀ f : (Fin (n+1) → X) → ℝ, avg (mass w) f = avg (joint w n) (f ∘ oldLast))

def freshData {X : Type} [Fintype X] {n : ℕ} (w M : X → ℝ)
    (E : (Fin n → X) → ℂ) (B : ℝ) (b : Bool) : Prop :=
  cavg (mass w) (fresh M E b) = coeff w M E b ∧
    avg (mass w) (fun u => ‖fresh M E b u‖) ≤ if b then 2*B*n*avg w M else B

end Branch
open Branch

def BranchSnocStatement : Prop :=
  ∀ (X : Type) [Fintype X] (w : X → ℝ) (n : ℕ), splitLast w n

def BranchFreshValueStatement : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ) (w M : X → ℝ) (E : (Fin n → X) → ℂ) (b : Bool),
    prob w → splitLast w n → cavg (mass w) (fresh M E b) = coeff w M E b

def BranchFreshNormStatement : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ) (w M : X → ℝ) (E : (Fin n → X) → ℂ) (B : ℝ) (b : Bool),
    prob w → (∀ x, 0 ≤ M x) → 0 ≤ B → (∀ u, ‖E u‖ ≤ B) → facts w M n →
    splitLast w n →
    avg (mass w) (fun u => ‖fresh M E b u‖) ≤ if b then 2*B*n*avg w M else B

def BranchFreshStatement : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ) (w M : X → ℝ) (E : (Fin n → X) → ℂ) (B : ℝ) (b : Bool),
    prob w → (∀ x, 0 ≤ M x) → 0 ≤ B → (∀ u, ‖E u‖ ≤ B) → facts w M n →
    freshData w M E B b

def BranchLocalityStatement : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] (F : Test n) (w : V → ℝ),
    isBlockTest n (fun σ => readOff F (weighted w σ))

def BranchTermCylinderStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), isBlockTest n x.outsideTest →
    ∀ (b : Bool) (g : x.G), isBlockTest (n+1) (x.term b g)

def BranchIndicesStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (u : Fin (n+1) → x.X) (g : x.G),
    (∑ j ∈ Finset.Ico 1 n, x.M g (pad u j)) = tail (x.M g) (Fin.init u)

def BranchTermValueStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), isBlockTest n x.outsideTest →
    ∀ (b : Bool) (g : x.G) (u : Fin (n+1) → x.X),
      (∑ j ∈ Finset.Ico 1 n, x.M g (pad u j)) = tail (x.M g) (Fin.init u) →
      x.term b g (pad u) = fresh (x.M g) (x.E g) b u

def BranchTermStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (b : Bool) (g : x.G), isBlockTest (n+1) (x.term b g) ∧
    (fun u : Fin (n+1) → x.X => x.term b g (pad u)) = fresh (x.M g) (x.E g) b

def BranchLinkStatement : Prop := ∀ (n : ℕ) (x : Site n), x.linked

end Parisi
