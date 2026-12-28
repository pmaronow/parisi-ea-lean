module
public import Parisi.Replicas.Statements.Cylinders

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Parisi

def repBadPairs {V : Type} (h : C(ℕ → Spin V, ℝ)) (ε : ℝ) (n : ℕ) :
    Set ((ℕ → Spin V) × (ℕ → Spin V)) :=
  {p | (∀ i < n, p.1 i = p.2 i) ∧ ε ≤ |h p.1 - h p.2|}

def RepBadClosedStatement : Prop :=
  ∀ (V : Type) (h : C(ℕ → Spin V, ℝ)) (ε : ℝ) (n : ℕ),
    IsClosed (repBadPairs h ε n)

def RepCutoffStatement : Prop :=
  ∀ (V : Type) (h : C(ℕ → Spin V, ℝ)) (ε : ℝ), 0 < ε →
    (∀ n, IsClosed (repBadPairs h ε n)) →
    ∃ n : ℕ, ∀ x y : ℕ → Spin V, (∀ i < n, x i = y i) → |h x - h y| < ε

def repPad {V : Type} (n : ℕ) (x : Fin n → Spin V) (i : ℕ) : Spin V :=
  if hi : i < n then x ⟨i, hi⟩ else fun _ => false

def repTruncate {V : Type} (n : ℕ) (σ : ℕ → Spin V) : ℕ → Spin V :=
  repPad n (fun i => σ i.val)

def RepPadStatement : Prop :=
  ∀ (V : Type) (n : ℕ), Continuous (repPad (V := V) n) ∧
    Continuous (repTruncate (V := V) n) ∧
    ∀ (σ : ℕ → Spin V) (i : ℕ), i < n → σ i = repTruncate n σ i

def RepApproxStatement : Prop :=
  ∀ (V : Type) (h : C(ℕ → Spin V, ℝ)),
    TendstoUniformly (fun n σ => h (repTruncate n σ)) h atTop

def repMean {V : Type} (f : (ℕ → Spin V) → ℝ) (G : Law (Spin V)) : ℝ :=
  ∫ σ, f σ ∂(replicas G).toMeasure

def RepMeanBoundStatement : Prop :=
  ∀ (V : Type) [Countable V] (f g : (ℕ → Spin V) → ℝ),
    Continuous f → Continuous g → ∀ δ : ℝ, (∀ σ, |f σ - g σ| ≤ δ) →
    ∀ G : Law (Spin V), Integrable f (replicas G).toMeasure ∧
      Integrable g (replicas G).toMeasure ∧ |repMean f G - repMean g G| ≤ δ

def RepUniformStatement : Prop :=
  ∀ (V : Type) [Countable V] (h : C(ℕ → Spin V, ℝ)),
    TendstoUniformly (fun n => repMean (fun σ => h (repTruncate n σ))) (repMean h) atTop

def RepContinuousStatement : Prop :=
  ∀ (V : Type) [Countable V], Continuous (replicas (X := Spin V))

end Parisi
