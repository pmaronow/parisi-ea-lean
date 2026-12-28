module
public import Parisi.Branch.Statements.Split

@[expose] public section
noncomputable section
namespace Parisi
open Local
namespace Branch

def gate (j : ℕ) (b : Bool) : ℝ := if j = 0 then (if b then 1 else 0) else 1

def fiber {X : Type} {n : ℕ} (q : X → Bool → ℝ) (u : Fin n → X) : ℝ :=
  ∑ v : Fin n → Bool, ∏ j, (q (u j) (v j) * gate j.val (v j))

def single {X : Type} (q : X → Bool → ℝ) (w M : X → ℝ) (s m : ℝ) : Prop :=
  ∀ τ b, q τ b = w τ * (if b then 1 else s * M τ) / (1 + s*m)

def spinSum {V : Type} [Fintype V] [DecidableEq V] (i : V) (n : ℕ)
    (H : Spin V → ℝ) (E : (Fin n → Spin (Outside i)) → ℂ) : ℂ :=
  cavg (mass (bw H)) (fun u =>
    if pad u 0 i then E (fun j => dropSite i (u j)) else 0)

namespace Site
variable {n : ℕ} (x : Site n)
def q (z : x.Z) (τ : x.X) (b : Bool) := bw (x.energy z) (extend x.i (τ,b))
def s (z : x.Z) := Real.exp (-2 * x.H z)
def positive (z : x.Z) : ℂ :=
  spinSum x.i n (x.energy z) (x.E (x.parts z).2.1)
def singleLaw (z : x.Z) : Prop :=
  let a := (x.parts z).1
  let g := (x.parts z).2.1
  single (x.q z) (x.w a g) (x.M g) (x.s z) (x.m a g)
def densityLaw : Prop :=
  ∀ z, x.positive z = x.Q (x.parts z).1 (x.parts z).2.1 (x.s z)
end Site
end Branch
open Branch

def BranchUnnormalizedStatement : Prop :=
  ∀ (n : ℕ) (x : Site n), x.energyLaw → ∀ (z : x.Z) (τ : x.X) (b : Bool),
    let a := (x.parts z).1
    let g := (x.parts z).2.1
    Real.exp (x.energy z (extend x.i (τ,b))) =
      Real.exp (x.H z) * Real.exp (x.plus a g τ) * (if b then 1 else x.s z * x.M g τ)

def BranchPartitionStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (z : x.Z),
    let a := (x.parts z).1
    let g := (x.parts z).2.1
    Function.Bijective (extend x.i) → prob (x.w a g) →
    (∀ τ b, Real.exp (x.energy z (extend x.i (τ,b))) =
      Real.exp (x.H z) * Real.exp (x.plus a g τ) * (if b then 1 else x.s z * x.M g τ)) →
    partition (x.energy z) = Real.exp (x.H z) * partition (x.plus a g) * (1+x.s z*x.m a g)

def BranchSingleRatioStatement : Prop :=
  ∀ (n : ℕ) (x : Site n) (z : x.Z),
    let a := (x.parts z).1
    let g := (x.parts z).2.1
    (∀ τ b, Real.exp (x.energy z (extend x.i (τ,b))) =
      Real.exp (x.H z) * Real.exp (x.plus a g τ) * (if b then 1 else x.s z * x.M g τ)) →
    partition (x.energy z) = Real.exp (x.H z) * partition (x.plus a g) * (1+x.s z*x.m a g) →
    x.singleLaw z

def BranchSingleStatement : Prop := ∀ (n : ℕ) (x : Site n) (z : x.Z), x.singleLaw z

def BranchLiftStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (i : V) (n : ℕ), Function.Bijective (extend i) →
    Function.Bijective (fun y : (Fin n → Spin (Outside i)) × (Fin n → Bool) =>
      fun j => extend i (y.1 j, y.2 j))

def BranchGateStatement : Prop :=
  ∀ (n : ℕ) (v : Fin n → Bool) (h : 1 ≤ n),
    (∏ j, gate j.val (v j)) = if v ⟨0,h⟩ then 1 else 0

def BranchFiberStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (i : V) (n : ℕ)
    (H : Spin V → ℝ) (E : (Fin n → Spin (Outside i)) → ℂ) (h : 1 ≤ n),
    Function.Bijective (fun y : (Fin n → Spin (Outside i)) × (Fin n → Bool) =>
      fun j => extend i (y.1 j, y.2 j)) →
    (∀ τ b, dropSite i (extend i (τ,b)) = τ ∧ extend i (τ,b) i = b) →
    (∀ v : Fin n → Bool, (∏ j, gate j.val (v j)) = if v ⟨0,h⟩ then 1 else 0) →
    spinSum i n H E = cavg (fiber (fun τ b => bw H (extend i (τ,b)))) E

def BranchFiberMassStatement : Prop :=
  ∀ (X : Type) (n : ℕ) (q : X → Bool → ℝ) (w M : X → ℝ) (s m : ℝ),
    single q w M s m → ∀ u : Fin n → X,
      fiber q u = mass w u * dens M m s u

def BranchDensityStatement : Prop := ∀ (n : ℕ) (x : Site n), x.densityLaw

end Parisi
