module
public import Parisi.Permutations.Statements.Relabel
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Local Contracts

def permSlope {V : Type} (K L Q : Profile V) (i j : V) : ℝ :=
  (L i j - K i j) * (1 - Q i j)

def PermEdgeCountStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (e : Edge V),
    (∑ i : V, ∑ j : V, if Sym2.mk i j = e.val then (1 : ℝ) else 0) = 2

def PermEdgeSelectStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (f : Edge V → ℝ) (G : Profile V),
    (∀ i, G i i = 0) → (∀ (e : Edge V) i j, e.val = Sym2.mk i j → f e = G i j) →
    ∀ i j, G i j = ∑ e : Edge V, (if Sym2.mk i j = e.val then (1 : ℝ) else 0) * f e

def PermDoubleCountStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (f : Edge V → ℝ) (G : Profile V),
    (∀ i, G i i = 0) → (∀ (e : Edge V) i j, e.val = Sym2.mk i j → f e = G i j) →
    (∑ i, ∑ j, G i j) = 2 * ∑ e, f e

def PermBondFactsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) (K : Profile V), ValidProfile K →
    (∀ e, 0 ≤ permBonds p K e) ∧
    ∀ (e : Edge V) i j, e.val = Sym2.mk i j → permBonds p K e = p.t * K i j

def PermOrderedRateStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K L : Profile V),
    ValidProfile K → ValidProfile L →
    varianceRate (fun _ : V => p.γ) (permBonds p K) (permBonds p L) 0 =
      p.t / 4 * ∑ i, ∑ j, permSlope K L (pairQ p K) i j

def PermSupportStatement : Prop :=
  ConcavityStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K L : Profile V),
    ValidProfile K → ValidProfile L →
    free (fun _ : V => p.γ) (permBonds p L) - free (fun _ : V => p.γ) (permBonds p K) ≤
      varianceRate (fun _ : V => p.γ) (permBonds p K) (permBonds p L) 0

end Parisi
