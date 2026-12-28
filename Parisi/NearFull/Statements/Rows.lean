module
public import Parisi.Local.Retention

@[expose] public section
noncomputable section
open Filter Set Topology
namespace Parisi
open Local

def nfFraction {V : Type} [Fintype V] (s : Finset V) : ℝ :=
  (s.card : ℝ) / Fintype.card V

def nfRadius (C : Radius) : Radius :=
  ⟨2 * C.val, by
    rw [two_mul]
    exact C.property.trans (le_add_of_nonneg_right (zero_le_one.trans C.property))⟩

def nfValidStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (K : Profile V) (α : ℝ) (s : Finset V),
    ValidProfile K → 0 < α → ValidProfile (retained K α s) ∧ ValidProfile (restored K α s)

def nfRowsStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (α : ℝ) (s : Finset V),
    let A := retained K α s
    let B := restored K α s
    (∀ i : s, row B i.val = row A i ∧ rowSq B i.val = rowSq A i) ∧
    (∀ i ∉ s, row B i = 0 ∧ rowSq B i = 0)

def nfRowLeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (C : Radius)
    (α : ℝ) (s : Finset V), ValidProfile K → (∀ i, row K i ≤ C.val) →
    α ∈ Ioo (1/2 : ℝ) 1 → ∀ i, row (retained K α s) i ≤ 2 * C.val

def nfControlStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (C : Radius)
    (α : ℝ) (s : Finset V), ValidProfile K → (∀ i, row K i ≤ C.val) →
    α ∈ Ioo (1/2 : ℝ) 1 →
    ValidProfile (retained K α s) ∧ ValidProfile (restored K α s) ∧
    (∀ i, row (retained K α s) i ≤ (nfRadius C).val) ∧
    (∀ i, row (restored K α s) i ≤ (nfRadius C).val)

def nfMeanStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Finset V), s.Nonempty →
    ∀ (a : s → ℝ) (b : V → ℝ) (c : ℝ), (∀ i : s, b i.val = a i) →
    (∀ i ∉ s, b i = c) → mean b = nfFraction s * mean a + (1 - nfFraction s) * c

def nfStatsStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : Profile V) (α : ℝ)
    (s : Finset V), s.Nonempty →
    let A := retained K α s
    let B := restored K α s
    mean (row B) = nfFraction s * mean (row A) ∧
    thin B = nfFraction s * thin A ∧
    defect B = nfFraction s * defect A + (1 - nfFraction s)

end Parisi
