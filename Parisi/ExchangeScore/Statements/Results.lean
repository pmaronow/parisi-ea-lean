module
public import Parisi.ExchangeScore.Statements.Orders
public import Parisi.Spatial.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

def XsRowMoveStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (m : ℕ),
    (∀ z w : Torus d L, torusDist (x+z) (x+w) = torusDist z w) ∧
    First 2 (fun σ => |row s 0 1 σ 0| ^ (2*m)) ∧
    ∀ σ : Config d L, row s 0 1 (move σ x) 0 = row s 0 1 σ x

def XsBaseMomentStatement : Prop :=
  AuxKernelStatement → ∀ (p : Parameters) (d : Dim) (L : Side)
    (i : System) (m : ℕ) (x s : Torus d L),
    expect p i ∅ (fun σ => |row s 0 1 σ x| ^ (2*m)) = rowMoment p i m s

def XsFactsStatement : Prop :=
  AuxKernelStatement → HeatStatement → SpinKernelStatement → ReplicasStatement →
    TorusProfileStatement → ∀ (p : Parameters) (d : Dim) (L : Side),
    scoreFacts p (Real.exp (32 * p.t)) d L ∧
    ∀ (i : System) (B : Finset (Torus d L)) (x s : Torus d L), s ≠ 0 →
      xsOrders p i B x s

def XsResultsStatement : Prop :=
  XsFactsStatement ∧ XsBaseMomentStatement ∧ XsCoeffStatement

end Parisi
