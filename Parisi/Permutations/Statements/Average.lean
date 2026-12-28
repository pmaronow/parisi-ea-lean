module
public import Parisi.Permutations.Statements.Swap
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
namespace Parisi
open Local Contracts

def permAverage {V : Type} [Fintype V] [DecidableEq V] (K : Profile V) : Profile V :=
  fun i j => mean (fun π : Equiv.Perm V => permRelabel K π i j)

def PermAverageValidStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    ValidProfile K → ValidProfile (permAverage K)

def PermAverageOrbitStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i j u v : V),
    i ≠ j → u ≠ v → permAverage K i j = permAverage K u v

def PermAverageTotalStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V),
    mean (row (permAverage K)) = mean (row K)

def PermFlatValueStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Profile V), 2 ≤ Fintype.card V →
    (∀ i, A i i = 0) → (∀ i j u v, i ≠ j → u ≠ v → A i j = A u v) →
    ∀ i j, i ≠ j → A i j = mean (row A) / ((Fintype.card V : ℝ) - 1)

def PermAverageEntryStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Profile V), 2 ≤ Fintype.card V →
    ValidProfile K → ∀ i j, i ≠ j →
    permAverage K i j = mean (row K) / ((Fintype.card V : ℝ) - 1)

def PermAverageBondsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    permBonds p (permAverage K) =
      ∑ π : Equiv.Perm V, (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ • permBonds p (permRelabel K π)

def PermJensenStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Nonempty I] (F : (J → ℝ) → ℝ) (s : I → J → ℝ) (r : ℝ),
    ConcaveOn ℝ {a : J → ℝ | ∀ j, 0 ≤ a j} F →
    (∀ i j, 0 ≤ s i j) → (∀ i, F (s i) = r) →
    r ≤ F (∑ i, (Fintype.card I : ℝ)⁻¹ • s i)

def PermFreeAverageStatement : Prop :=
  ConcavityStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    ValidProfile K →
    free (fun _ : V => p.γ) (permBonds p K) ≤ free (fun _ : V => p.γ) (permBonds p (permAverage K))

end Parisi
