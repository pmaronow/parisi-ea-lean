module
public import Parisi.NearFull.Statements.Rows
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Parisi
open Local Contracts

def nfCompleteStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V],
    ∃ K : Profile V, ValidProfile K ∧ mean (row K) = (Fintype.card V : ℝ) - 1 ∧
      ∀ (α : ℝ) (s : Finset V), s.Nonempty →
        mean (row (retained K α s)) = ((s.card : ℝ) - 1) / α

def nfMissingCalcStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (α : ℝ) (f : Finset V → ℝ), 0 < α →
    distinguished α (fun _ : Finset V => 1) = 1 →
    distinguished α f = (Fintype.card V : ℝ) - 1 →
    (∀ s : Finset V, s.Nonempty → f s = ((s.card : ℝ) - 1) / α) →
    distinguished α (fun s : Finset V => 1 - nfFraction s) =
      (1 - α) * (1 - 1 / (Fintype.card V : ℝ))

def nfMissingStatement : Prop :=
  RetentionIdentityStatement → ∀ (_p : Parameters) (V : Type) [Fintype V]
    [DecidableEq V] [Nonempty V] (α : ℝ), α ∈ Ioo (0 : ℝ) 1 →
    distinguished α (fun s : Finset V => 1 - nfFraction s) =
      (1 - α) * (1 - 1 / (Fintype.card V : ℝ))

def nfMinStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (α : ℝ), α ∈ Ioo (0 : ℝ) 1 →
    distinguished α (fun _ : Finset V => 1) = 1 →
    ∀ f : Finset V → ℝ, ∃ s, s.Nonempty ∧ f s ≤ distinguished α f

def nfWindowStatement : Prop :=
  ∀ (f : ℝ → ℝ) (ε : ℝ), ε ∈ Ioo (0 : ℝ) 1 →
    IntegrableOn f (Ioo (0 : ℝ) 1) → (∀ α ∈ Ioo (0 : ℝ) 1, 0 ≤ f α) →
    (∫ α in Ioo (0 : ℝ) 1, f α) < ε ^ 2 / 8 →
    ∃ α ∈ Ioo (1/2 : ℝ) 1, 1 - ε / 2 < α ∧ f α < ε / 4

def nfLoss {V : Type} [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (α : ℝ) (s : Finset V) : ℝ :=
  (1 - nfFraction s) + |increment p (retained K α s) - optimum p| +
    thin (retained K α s) + defect (retained K α s)

def nfLossMeanStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (α : ℝ),
    distinguished α (nfLoss p K α) =
      distinguished α (fun s : Finset V => 1 - nfFraction s) + meanGap p K α +
      distinguished α (fun s => thin (retained K α s)) +
      distinguished α (fun s => defect (retained K α s))

def nfLossArithStatement : Prop :=
  ∀ (N : ℕ) (ε α b δ g : ℝ), 0 < N → 0 < ε → α ∈ Ioo (1/2 : ℝ) 1 →
    1 - ε / 2 < α → 0 ≤ b → δ + 3 * b < ε / 4 → g < ε / 4 →
    (1 - α) * (1 - 1 / (N : ℝ)) + g + b / α + (δ + (1 - α) / α * b) < ε

def nfNonnegStatement : Prop :=
  ∀ (V : Type) [Fintype V] (K : Profile V), 0 ≤ thin K ∧ 0 ≤ defect K

def nfNear {V : Type} [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (ε α : ℝ) (s : Finset V) : Prop :=
  |α - 1| < ε ∧ |nfFraction s - 1| < ε ∧
    |increment p (retained K α s) - optimum p| < ε ∧
    |thin (retained K α s) - 0| < ε ∧ |defect (retained K α s) - 0| < ε

def nfLossNearStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V) (ε α : ℝ) (s : Finset V), s.Nonempty →
    0 < ε → α < 1 → 1 - ε / 2 < α →
    0 ≤ thin (retained K α s) → 0 ≤ defect (retained K α s) →
    nfLoss p K α s < ε → nfNear p K ε α s

def nfPickStatement : Prop :=
  RetentionIdentityStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V) (ε : ℝ), ValidProfile K → ε ∈ Ioo (0 : ℝ) 1 →
    IntegrableOn (meanGap p K) (Ioo (0 : ℝ) 1) →
    (∫ α in Ioo (0 : ℝ) 1, meanGap p K α) < ε ^ 2 / 8 →
    defect K + 3 * thin K < ε / 4 →
    ∃ α ∈ Ioo (1/2 : ℝ) 1, ∃ s : Finset V, s.Nonempty ∧ nfNear p K ε α s

def nfSmallStatement : Prop :=
  RetentionStatement → ∀ (p : Parameters) (C : Radius) (D : ℕ → System),
    regular C D → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      IntegrableOn (meanGap p (D n).K) (Ioo (0 : ℝ) 1) ∧
      (∫ α in Ioo (0 : ℝ) 1, meanGap p (D n).K α) < ε ^ 2 / 8 ∧
      defect (D n).K + 3 * thin (D n).K < ε / 4

def nfFixedStatement : Prop :=
  RetentionIdentityStatement → RetentionStatement →
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      ∃ α ∈ Ioo (1/2 : ℝ) 1, ∃ s : Finset (D n).V, s.Nonempty ∧ nfNear p (D n).K ε α s

def nfDiagonalStatement : Prop :=
  ∀ P : ℕ → ℝ → Prop, (∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, P n ε) →
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n in atTop, P n (r n)

def nfFillStatement : Prop :=
  ∀ (p : Parameters) (D : ℕ → System) (r : ℕ → ℝ),
    (∀ᶠ n in atTop, ∃ α ∈ Ioo (1/2 : ℝ) 1,
      ∃ s : Finset (D n).V, s.Nonempty ∧ nfNear p (D n).K (r n) α s) →
    ∃ (α : ℕ → ℝ) (s : ∀ n, Finset (D n).V),
      (∀ n, α n ∈ Ioo (1/2 : ℝ) 1 ∧ (s n).Nonempty) ∧
      ∀ᶠ n in atTop, nfNear p (D n).K (r n) (α n) (s n)

def nfSelected (p : Parameters) (D : ℕ → System) (α : ℕ → ℝ)
    (s : ∀ n, Finset (D n).V) : Prop :=
  (∀ n, α n ∈ Ioo (1/2 : ℝ) 1 ∧ (s n).Nonempty) ∧
  Tendsto α atTop (𝓝 1) ∧ Tendsto (fun n => nfFraction (s n)) atTop (𝓝 1) ∧
  Tendsto (fun n => increment p (retained (D n).K (α n) (s n))) atTop (𝓝 (optimum p)) ∧
  Tendsto (fun n => thin (retained (D n).K (α n) (s n))) atTop (𝓝 0) ∧
  Tendsto (fun n => defect (retained (D n).K (α n) (s n))) atTop (𝓝 0)

def nfLimitsStatement : Prop :=
  ∀ (p : Parameters) (D : ℕ → System) (r α : ℕ → ℝ) (s : ∀ n, Finset (D n).V),
    Tendsto r atTop (𝓝 0) → (∀ n, α n ∈ Ioo (1/2 : ℝ) 1 ∧ (s n).Nonempty) →
    (∀ᶠ n in atTop, nfNear p (D n).K (r n) (α n) (s n)) → nfSelected p D α s

def nfSelectionStatement : Prop :=
  RetentionIdentityStatement → RetentionStatement →
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∃ (α : ℕ → ℝ) (s : ∀ n, Finset (D n).V), nfSelected p D α s

end Parisi
