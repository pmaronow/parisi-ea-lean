module
public import Parisi.NearFull.Statements.Rows

@[expose] public section
noncomputable section
open Filter Set Topology
namespace Parisi
open Local

abbrev NFOrdered (V : Type) := {x : V × V // x.1 ≠ x.2}

def nfForget {V : Type} (x : NFOrdered V) : Edge V :=
  ⟨Sym2.mk x.val.1 x.val.2, fun h => x.property (Sym2.mk_isDiag_iff.mp h)⟩

def nfFiberStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d : Edge V),
    Fintype.card {x : NFOrdered V // nfForget x = d} = 2

def nfDoubleStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    (∀ d : Edge V, Fintype.card {x : NFOrdered V // nfForget x = d} = 2) →
    ∀ (a : Edge V → ℝ) (b : V → V → ℝ), (∀ i, b i i = 0) →
    (∀ x : NFOrdered V, b x.val.1 x.val.2 = a (nfForget x)) →
    (∑ i, ∑ j, b i j) = 2 * ∑ d, a d

def nfDelta {V : Type} (p : Parameters) (K B : Profile V) (i j : V) : ℝ :=
  (Real.sqrt (p.t * K i j) - Real.sqrt (p.t * B i j)) ^ 2

def nfEdgeDeltaStatement : Prop :=
  ∀ (p : Parameters) (V : Type) (K B : Profile V), ValidProfile K → ValidProfile B →
    (∀ i, nfDelta p K B i i = 0) ∧
    ∀ x : NFOrdered V, nfDelta p K B x.val.1 x.val.2 =
      (amplitudes p K (.inr (nfForget x)) - amplitudes p B (.inr (nfForget x))) ^ 2

def nfDoubleCostStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K B : Profile V),
    ValidProfile K → ValidProfile B →
    (∑ i, ∑ j, nfDelta p K B i j) = 2 * amplitudeCost p K B

def nfScale (α : ℝ) : ℝ := (1 / Real.sqrt α - 1) ^ 2

def nfGone {V : Type} [DecidableEq V] (s : Finset V) (i : V) : ℝ :=
  if i ∈ s then 0 else 1

def nfChargeStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [DecidableEq V] (K : Profile V) (α : ℝ) (s : Finset V),
    ValidProfile K → 0 < α → ∀ i j,
    nfDelta p K (restored K α s) i j ≤
      p.t * K i j * (nfScale α + nfGone s i + nfGone s j)

def nfChargeSumStatement : Prop :=
  ∀ (V : Type) [Fintype V] (K : Profile V), ValidProfile K →
    ∀ (t q : ℝ) (u : V → ℝ),
    (∑ i, ∑ j, t * K i j * (q + u i + u j)) =
      t * (q * (∑ i, row K i) + 2 * ∑ i, u i * row K i)

def nfChargeBoundsStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (C : Radius) (s : Finset V),
    (∀ i, row K i ≤ C.val) →
    (∑ i, row K i) ≤ Fintype.card V * C.val ∧
    (∑ i, nfGone s i * row K i) ≤ ((Fintype.card V : ℝ) - s.card) * C.val

def nfNormalizeStatement : Prop :=
  ∀ (N : ℕ) (m t c q a r u : ℝ), 0 < N → 0 < t → 0 ≤ q →
    2 * a ≤ t * (q * r + 2 * u) → r ≤ N * c → u ≤ (N - m) * c →
    a / N ≤ (t * c / 2) * q + t * c * (1 - m / N)

def nfCostBoundStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (K : Profile V) (C : Radius) (α : ℝ) (s : Finset V),
    ValidProfile K → (∀ i, row K i ≤ C.val) → 0 < α →
    amplitudeCost p K (restored K α s) / Fintype.card V ≤
      (p.t * C.val / 2) * nfScale α + p.t * C.val * (1 - nfFraction s)

def nfSqueezeStatement : Prop :=
  ∀ (t c : ℝ) (α f a : ℕ → ℝ), Tendsto α atTop (𝓝 1) → Tendsto f atTop (𝓝 1) →
    (∀ n, 0 ≤ a n) →
    (∀ n, a n ≤ (t * c / 2) * nfScale (α n) + t * c * (1 - f n)) →
    Tendsto a atTop (𝓝 0)

def nfCloseStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (α : ℕ → ℝ)
    (s : ∀ n, Finset (D n).V), regular C D → (∀ n, 0 < α n) →
    Tendsto α atTop (𝓝 1) → Tendsto (fun n => nfFraction (s n)) atTop (𝓝 1) →
    closeCost p D (fun n => restored (D n).K (α n) (s n))

end Parisi
