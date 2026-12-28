module
public import Parisi.Replicas.Statements.Sampling

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi

def repSites {V : Type} (A : Finset V) (σ : Spin V) : Spin A :=
  fun x => σ x.val

def RepSitesStatement : Prop :=
  ∀ (V : Type) [Countable V] (A : Finset V),
    Continuous (repSites A) ∧ Measurable (repSites A) ∧
    ∀ s : Spin A, repSites A ⁻¹' {s} = cylinder A s ∧ IsClopen (cylinder A s)

def RepSitesLawStatement : Prop :=
  ∀ (V : Type) (A : Finset V), Measurable (repSites A) →
    ∀ (G : Law (Spin V)) (n : ℕ),
      MeasurePreserving (fun σ : Fin n → Spin V => fun i => repSites A (σ i))
        (Measure.pi (fun _ : Fin n => G.toMeasure))
        (Measure.pi (fun _ : Fin n => (G.map (repSites A)).toMeasure))

def RepAtomStatement : Prop :=
  ∀ (V : Type) (A : Finset V), Measurable (repSites A) →
    (∀ s : Spin A, repSites A ⁻¹' {s} = cylinder A s) →
    ∀ (G : Law (Spin V)) (n : ℕ) (s : Fin n → Spin A),
      (Measure.pi (fun _ : Fin n => (G.map (repSites A)).toMeasure)).real {s} =
        ∏ i, G.toMeasure.real (cylinder A (s i))

def RepPolynomialStatement : Prop :=
  ∀ (V : Type) [Countable V] [DecidableEq V] (A : Finset V) (n : ℕ)
    (F : (Fin n → Spin A) → ℝ) (G : Law (Spin V)),
    finiteSpinTest A n F G =
      ∫ s, F s ∂Measure.pi (fun _ : Fin n => (G.map (repSites A)).toMeasure)

def RepCylinderEvalStatement : Prop :=
  ∀ (V : Type) [Countable V] [DecidableEq V] (A : Finset V) (n : ℕ)
    (F : (Fin n → Spin A) → ℝ) (G : Law (Spin V)),
    Integrable (fun σ => F (fun i x => σ i.val x.val)) (replicas G).toMeasure ∧
    finiteSpinTest A n F G =
      ∫ σ, F (fun i x => σ i.val x.val) ∂(replicas G).toMeasure

def RepCylinderTestStatement : Prop :=
  ∀ (V : Type) [Countable V] (A : Finset V), Continuous (repSites A) →
    ∀ (n : ℕ) (F : (Fin n → Spin A) → ℝ),
      Continuous (fun s : Fin n → Spin V => F (fun i => repSites A (s i)))

def RepPrefixStatement : Prop :=
  ∀ (V : Type) [Countable V] (n : ℕ) (h : (Fin n → Spin V) → ℝ), Continuous h →
    Continuous (fun G : Law (Spin V) => ∫ σ, h (fun i => σ i.val) ∂(replicas G).toMeasure)

def RepFiniteSpinStatement : Prop :=
  ∀ (V : Type) [Countable V] [DecidableEq V] (A : Finset V) (n : ℕ)
    (F : (Fin n → Spin A) → ℝ), Continuous (finiteSpinTest A n F) ∧
    ∀ G : Law (Spin V), finiteSpinTest A n F G =
      ∫ σ, F (fun i x => σ i.val x.val) ∂(replicas G).toMeasure

end Parisi
