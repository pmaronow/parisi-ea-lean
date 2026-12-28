module
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Main

variable {k m n : ℕ}

def wtSquare (s : Fin k × Fin n × Fin n) (Y Z : Fin k → Block 1 n) : ℝ :=
  ((Y s.1 s.2.1 s.2.2).val - (Z s.1 s.2.1 s.2.2).val) ^ 2

def wtRead (n : ℕ) (a : Fin k → Fin m) (f : C(Fin k → Block 1 n, ℝ)) :
    C(Fin m → Arr, ℝ) :=
  ⟨fun R => f (fun l => block n (R (a l))), by unfold block; fun_prop⟩

def wtSqTest (s : Fin k × Fin n × Fin n) : C(Fin (k+1) → Arr, ℝ) :=
  ⟨fun R => wtSquare s (fun l => block n (R l.succ)) (fun _ => block n (R 0)),
    by unfold wtSquare block; fun_prop⟩

def WTBlockRadiusStatement : Prop :=
  ∀ (k n : ℕ) (Y Z : Fin k → Block 1 n) (δ : ℝ), 0 < δ →
    (∑ s, wtSquare s Y Z) < δ ^ 2 → dist Y Z < δ

def WTCompactTestStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (f : C(X, ℝ)) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y z : X) (D : ℝ), 0 ≤ D →
      (∀ δ : ℝ, 0 < δ → D < δ ^ 2 → dist y z < δ) →
      |f y - f z| ≤ ε + C * D

def WTIntegrateStatement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Law X) (I : Type) [Fintype I] (f g : C(X, ℝ)) (e : I → C(X, ℝ)) (ε C : ℝ),
    (∀ x, |f x - g x| ≤ ε + C * ∑ s, e s x) →
      |(∫ x, f x ∂μ.toMeasure) - (∫ x, g x ∂μ.toMeasure)| ≤
        ε + C * ∑ s, ∫ x, e s x ∂μ.toMeasure

def WTReadoutStatement : Prop :=
  ∀ (k n : ℕ) (p : Parameters) (d : Dim) (L : Side) (A : Fin k → Window (Torus d L))
    (x : Torus d L) (f : C(Fin k → Block 1 n, ℝ)) (μ : Law (Fin (k+1) → Arr)),
    (∀ g : C(Fin (k+1) → Arr, ℝ), (∫ R, g R ∂μ.toMeasure) =
      average (finite p d L) (fun σ => g fun i => window
        (Fin.cons (α := fun _ => Window (Torus d L)) (neighbors x) A i) σ)) →
    (∫ R, wtRead n Fin.succ f R ∂μ.toMeasure) =
      average (finite p d L) (fun σ => f fun l => block n (window (A l) σ)) ∧
    (∫ R, wtRead n (fun _ => (0 : Fin (k+1))) f R ∂μ.toMeasure) =
      average (finite p d L) (fun σ => f fun _ => block n (window (neighbors x) σ)) ∧
    ∀ s : Fin k × Fin n × Fin n, (∫ R, wtSqTest s R ∂μ.toMeasure) =
      centerError p (A s.1) x s.2.1.val s.2.2.val

def WTBlockMajorantStatement : Prop :=
  ∀ (k n : ℕ) (f : C(Fin k → Block 1 n, ℝ)) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y Z : Fin k → Block 1 n,
      |f Y - f Z| ≤ ε + C * ∑ s, wtSquare s Y Z

def WTBlockIntegralStatement : Prop :=
  ∀ (k n : ℕ) (f : C(Fin k → Block 1 n, ℝ)) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Law (Fin (k+1) → Arr),
      |(∫ R, wtRead n Fin.succ f R ∂μ.toMeasure) -
        (∫ R, wtRead n (fun _ => (0 : Fin (k+1))) f R ∂μ.toMeasure)| ≤
        ε + C * ∑ s : Fin k × Fin n × Fin n, ∫ R, wtSqTest s R ∂μ.toMeasure

def WTBlockBoundStatement : Prop :=
  ∀ (k n : ℕ) (f : C(Fin k → Block 1 n, ℝ)) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Parameters) (d : Dim) (L : Side)
      (A : Fin k → Window (Torus d L)) (x : Torus d L),
      |average (finite p d L) (fun σ => f fun l => block n (window (A l) σ)) -
        average (finite p d L) (fun σ => f fun _ => block n (window (neighbors x) σ))| ≤
        ε + C * ∑ s : Fin k × Fin n × Fin n, centerError p (A s.1) x s.2.1.val s.2.2.val

end Parisi
