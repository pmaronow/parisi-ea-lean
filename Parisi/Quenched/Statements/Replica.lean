module
public import Parisi.Core.Interface
public import Mathlib.Data.Nat.Pairing

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi

def quenchedArrayTest {k n : ℕ} (j : Fin n → Fin k) (f : Fin n → C(Signed, ℝ))
    (R : Fin k → Arr) : ℝ :=
  ∏ m, f m (R (j m) (2 * m.val) (2 * m.val + 1))

def quenchedSlot (n : ℕ) (p : Fin n × ℕ) : ℕ :=
  if p.2 < 2 then 2 * p.1.val + p.2 else 2 * n + Nat.pair p.1.val p.2

def quenchedRows {X : Type} {n : ℕ} (e : Fin n × ℕ → ℕ)
    (σ : ℕ → X) (i : Fin n) (t : ℕ) : X :=
  σ (e (i, t))

def QuenchedMapStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] [CompactSpace Y] (P : Law X) (T : X → Y) (g : Y → ℝ),
    Measurable T → Continuous g →
      Integrable g (P.map T).toMeasure ∧
      Integrable (fun x => g (T x)) P.toMeasure ∧
      (∫ y, g y ∂(P.map T).toMeasure) = ∫ x, g (T x) ∂P.toMeasure

def QuenchedSlotsStatement : Prop :=
  ∀ n : ℕ, Function.Injective (quenchedSlot n)

def QuenchedReindexStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (G : Law X) (n : ℕ) (e : Fin n × ℕ → ℕ),
    Function.Injective e →
      MeasurePreserving (quenchedRows (X := X) e) (replicas G).toMeasure
        (Measure.pi fun _ : Fin n => (replicas G).toMeasure)

def QuenchedFubiniStatement : Prop :=
  ∀ (Ω X : Type) [MeasurableSpace Ω] [MeasurableSpace X] (P : Law Ω) (D : Law X)
    (n : ℕ) (T : Ω → Fin n → X),
    MeasurePreserving T P.toMeasure (Measure.pi fun _ : Fin n => D.toMeasure) →
    ∀ (h : Fin n → X → ℝ), (∀ i, Integrable (h i) D.toMeasure) →
      Integrable (fun ω => ∏ i, h i (T ω i)) P.toMeasure ∧
      (∫ ω, ∏ i, h i (T ω i) ∂P.toMeasure) = ∏ i, ∫ x, h i x ∂D.toMeasure

def QuenchedRowsStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (G : Law X) (n : ℕ) (h : Fin n → (ℕ → X) → ℝ),
    (∀ i, Integrable (h i) (replicas G).toMeasure) →
    let T := quenchedRows (X := X) (quenchedSlot n)
    Integrable (fun σ => ∏ i, h i (T σ i)) (replicas G).toMeasure ∧
    (∫ σ, ∏ i, h i (T σ i) ∂(replicas G).toMeasure) =
      ∏ i, ∫ τ, h i τ ∂(replicas G).toMeasure

def QuenchedOnePairStatement : Prop :=
  Contracts.ReplicasStatement →
  ∀ (V : Type) [Countable V] (G : Law (Spin V)) (A : Window V) (f : C(Signed, ℝ)),
    let T := fun σ => window A σ 0 1
    Measurable T ∧ Integrable f (conditional A G).toMeasure ∧
    Integrable (fun σ => f (T σ)) (replicas G).toMeasure ∧
    (∫ x, f x ∂(conditional A G).toMeasure) = ∫ σ, f (T σ) ∂(replicas G).toMeasure

def QuenchedFixedStatement : Prop :=
  Contracts.ReplicasStatement →
  ∀ (V : Type) [Countable V] (G : Law (Spin V)) (k n : ℕ)
    (A : Fin k → Window V) (j : Fin n → Fin k) (f : Fin n → C(Signed, ℝ)),
    let F := fun σ => quenchedArrayTest j f (fun i => window (A i) σ)
    Integrable F (replicas G).toMeasure ∧
    (∫ σ, F σ ∂(replicas G).toMeasure) =
      evalProduct j f (fun i => conditional (A i) G)

end Parisi
