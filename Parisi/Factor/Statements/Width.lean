module
public import Parisi.Factor.Statements.Comparison

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

variable {V : Type} {n : ℕ}

def faRowVector (K : Profile V) (r q : Pairs n × V) : ℝ :=
  if q.1 = r.1 then K r.2 q.2 else 0

def faRowSliceStatement : Prop :=
  ∀ (V : Type) [Fintype V] (n : ℕ) (K : Profile V) (r : Pairs n × V),
    sqNorm (faRowVector K r) = rowSq K r.2 ∧
    ∀ g, lin (faRowVector K r) g = ∑ j, K r.2 j * g (r.1,j)

def faTransposeStatement : Prop :=
  ∀ (V : Type) [Fintype V] (n : ℕ) (K : Profile V) (A : ℝ)
    (v : FaSigns n V) (g : Pairs n × V → ℝ), ValidProfile K →
    lin (faHeight K A v) g =
      A * ∑ r : Pairs n × V, sign (v r) * ∑ j, K r.2 j * g (r.1,j)

def faSignMaxStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (A : ℝ) (x : I → ℝ), 0 ≤ A →
    maxVal (fun v : I → Bool => A * ∑ r, sign (v r) * x r) = A * ∑ r, |x r|

def faPathMaxStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (K : Profile V) (A : ℝ),
    ValidProfile K → 0 ≤ A → ∀ g, faGaussianPeak n K A g =
      A * ∑ r : Pairs n × V, |lin (faRowVector K r) g|

def faNormalSqStatement : Prop :=
  GaussianStatement → ∀ (I : Type) [Fintype I] (a : I → ℝ),
    MemLp (lin a) 2 (iid I).toMeasure ∧
    (∫ g, lin a g ^ 2 ∂(iid I).toMeasure) = sqNorm a

def faAbsMomentStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Law Ω) (X : Ω → ℝ), MemLp X 2 P.toMeasure →
    Integrable (fun x => |X x|) P.toMeasure ∧
    (∫ x, |X x| ∂P.toMeasure) ≤ Real.sqrt (∫ x, X x ^ 2 ∂P.toMeasure)

def faRowMomentStatement : Prop :=
  GaussianStatement → ∀ (V : Type) [Fintype V] (n : ℕ) (K : Profile V) (r : Pairs n × V),
    Integrable (fun g => |lin (faRowVector K r) g|) (iid (Pairs n × V)).toMeasure ∧
    (∫ g, |lin (faRowVector K r) g| ∂(iid (Pairs n × V)).toMeasure) ≤ Real.sqrt (rowSq K r.2)

def faRmsStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (K : Profile V),
    (∑ i, Real.sqrt (rowSq K i)) ≤ Fintype.card V * Real.sqrt (thin K)

def faIntegrateRowsStatement : Prop :=
  ∀ (V J Ω : Type) [Fintype V] [Fintype J] [MeasurableSpace Ω] (P : Law Ω)
    (X : J × V → Ω → ℝ) (b : V → ℝ) (A B : ℝ), 0 ≤ A → (∑ i, b i) ≤ B →
    (∀ r, Integrable (X r) P.toMeasure ∧ (∫ g, X r g ∂P.toMeasure) ≤ b r.2) →
    Integrable (fun g => A * ∑ r, X r g) P.toMeasure ∧
    (∫ g, A * ∑ r, X r g ∂P.toMeasure) ≤ (A * Fintype.card J) * B

def faWidthStatement : Prop :=
  GaussianStatement → ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (n : ℕ)
    (K : Profile V) (A : ℝ), ValidProfile K → 0 ≤ A →
    Integrable (faGaussianPeak n K A) (iid (Pairs n × V)).toMeasure ∧
    (∫ g, faGaussianPeak n K A g ∂(iid (Pairs n × V)).toMeasure) ≤
      (A * Fintype.card (Pairs n)) * (Fintype.card V * Real.sqrt (thin K))

end Parisi
