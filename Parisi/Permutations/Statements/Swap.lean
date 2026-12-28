module
public import Parisi.Permutations.Statements.Rate
public import Parisi.Permutations.Statements.Trace

@[expose] public section
noncomputable section
namespace Parisi
open Local Contracts

def PermRelabelValidStatement : Prop :=
  ∀ (V : Type) (K : Profile V) (π : Equiv.Perm V),
    ValidProfile K → ValidProfile (permRelabel K π)

def PermExteriorSumStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Profile V) (x y : V), x ≠ y →
    (∀ i j, G i j = G j i) → G x x = 0 → G y y = 0 → G x y = 0 →
    (∀ i j, i ≠ x → i ≠ y → j ≠ x → j ≠ y → G i j = 0) →
    (∑ i, ∑ j, G i j) =
      2 * ∑ j ∈ (Finset.univ.erase x).erase y, (G x j + G y j)

def PermSwapSupportStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (K Q : Profile V) (x y : V),
    ValidProfile K → (∀ i j, Q i j = Q j i) →
    let G := permSlope K (permRelabel K (Equiv.swap x y)) Q
    (∀ i j, G i j = G j i) ∧ G x x = 0 ∧ G y y = 0 ∧ G x y = 0 ∧
    (∀ i j, i ≠ x → i ≠ y → j ≠ x → j ≠ y → G i j = 0)

def PermSwapRateStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    ValidProfile K → ∀ x y, x ≠ y →
    varianceRate (fun _ : V => p.γ) (permBonds p K)
      (permBonds p (permRelabel K (Equiv.swap x y))) 0 =
        p.t / 2 * transposition p K x y

def PermSwapSignStatement : Prop :=
  ConcavityStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    ValidProfile K → ∀ x y, x ≠ y → 0 ≤ transposition p K x y

def PermWeightedSignStatement : Prop :=
  ProfileStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (K : Profile V) (C : Radius), ValidProfile K → (∀ i, row K i ≤ C.val) →
    (∀ x y, x ≠ y → 0 ≤ transposition p K x y) →
    second p K ≤ first p K + C.val * Real.sqrt (defect K) + thin K

end Parisi
