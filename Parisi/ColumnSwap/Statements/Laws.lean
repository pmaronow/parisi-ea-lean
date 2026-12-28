module
public import Parisi.ColumnSwap.Statements.Shorten

@[expose] public section
noncomputable section
namespace Parisi
open Spatial MeasureTheory

namespace ColumnSwap
variable {d : Dim} {L : Side}

abbrev Slots (d : Dim) (L : Side) (n : ℕ) :=
  ↥(Finset.range n) → Spin (Torus d L)

def pad {n : ℕ} (a : Slots d L n) : Config d L :=
  fun j => if h : j ∈ Finset.range n then a ⟨j,h⟩ else fun _ => true

def weight {n : ℕ} (G : Law (Spin (Torus d L))) (a : Slots d L n) : ℝ :=
  ∏ j, G.toMeasure.real {a j}

def kernelAt (p : Parameters) (i : System) (B : Finset (Torus d L)) :
    Env d L → Law (Spin (Torus d L)) :=
  (auxSpin p (torusK d L) (amp d L i ∅)).conditionPlus B

def table {n : ℕ} (p : Parameters) (i : System) (B : Finset (Torus d L))
    (a : Slots d L n) : ℝ :=
  ∫ ω, weight (kernelAt p i B ω) a ∂ambient d L

def laws (p : Parameters) (i : System) (d : Dim) (L : Side) (n : ℕ) : Prop :=
  ∀ B : Finset (Torus d L),
    (∀ a : Slots d L n, 0 ≤ table p i B a) ∧
    (∑ a : Slots d L n, table p i B a) = 1 ∧
    ∀ f : Test d L, First n f →
      expect p i B f = ∑ a : Slots d L n, table p i B a * f (pad a)

def avg (p : Parameters) (i : System) (B : Finset (Torus d L)) (G : Field d L) : ℝ :=
  mean fun x => expect p i (shiftPins x B) (fun σ => G σ x)

def atNode (p : Parameters) (i : System) (B : Finset (Torus d L)) (F : Field d L)
    (N : Node d L) : ℝ := avg p i B (fun σ x => F σ x * result N σ x)

def covariant (G : Field d L) : Prop := ∀ σ x, G σ x = G (move σ x) 0

end ColumnSwap
open ColumnSwap

def csAmbientStatement : Prop :=
  ∀ {p : Parameters} {d : Dim} {L : Side}, auxFacts p d L → IsProbabilityMeasure (ambient d L)

def csRestrictedStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n : ℕ) (f : Test d L), First n f →
    Measurable f ∧ (∀ σ, f σ = f (pad ((Finset.range n).restrict σ))) ∧
      ∀ G : Law (Spin (Torus d L)), Integrable f (replicas G).toMeasure

def csInnerStatement : Prop :=
  csRestrictedStatement →
  ∀ {d : Dim} {L : Side} (G : Law (Spin (Torus d L))) (n : ℕ) (f : Test d L),
    First n f → Integrable f (replicas G).toMeasure ∧
    (∫ σ, f σ ∂(replicas G).toMeasure) =
      ∑ a : Slots d L n, weight G a * f (pad a)

def csWeightStatement : Prop :=
  ∀ {d : Dim} {L : Side}, IsProbabilityMeasure (ambient d L) →
    ∀ (K : Env d L → Law (Spin (Torus d L))), Measurable K →
    ∀ {n : ℕ} (a : Slots d L n), (∀ ω, 0 ≤ weight (K ω) a) ∧
      Measurable (fun ω => weight (K ω) a) ∧ Integrable (fun ω => weight (K ω) a) (ambient d L)

def csIntegrateStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (B : Finset (Torus d L)) (n : ℕ),
    (∀ a : Slots d L n, Integrable (fun ω => weight (kernelAt p i B ω) a) (ambient d L)) →
    ∀ f : Test d L,
      (∀ ω, Integrable f (replicas (kernelAt p i B ω)).toMeasure ∧
        (∫ σ, f σ ∂(replicas (kernelAt p i B ω)).toMeasure) =
        ∑ a : Slots d L n, weight (kernelAt p i B ω) a * f (pad a)) →
      Integrable (fun ω => ∫ σ, f σ ∂(replicas (kernelAt p i B ω)).toMeasure) (ambient d L) ∧
      expect p i B f = ∑ a : Slots d L n, table p i B a * f (pad a)

def csLawsStatement : Prop :=
  ∀ {p : Parameters} {d : Dim} {L : Side}, auxFacts p d L →
    ∀ (i : System) (n : ℕ), laws p i d L n

def csFirstMatrixStatement : Prop :=
  csFormBoundStatement →
  ∀ {d : Dim} {L : Side} (J : Chain d L) (r : Torus d L) (n R : ℕ), chainOK J r n R →
    ∀ σ τ : Config d L, (∀ a < n, σ a = τ a) → matrix J σ = matrix J τ

def csFirstNodeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (N : Node d L) (r : Torus d L) (n v R : ℕ),
    N.OK r n v R → FieldFirst n (result N)

def csFirstInteractionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (N : Node d L) (r : Torus d L) (n v R : ℕ),
    N.OK r n v R → ∀ F : Field d L, FieldFirst n F → ∀ x y, First n (interaction N F x y)

def csTranslateConvStatement : Prop :=
  ∀ {d : Dim} {L : Side}, distOK d L → SpectrumFacts d L →
    ∀ s a x y : Torus d L, convolve s false (a+x) (a+y) = convolve s false x y

def csTranslateMatrixStatement : Prop :=
  csTranslateConvStatement →
  ∀ {d : Dim} {L : Side}, distOK d L → SpectrumFacts d L →
    ∀ (J : Chain d L) (σ : Config d L) (a x y : Torus d L),
      matrix J σ false (a+x) (a+y) = matrix J (move σ a) false x y

def csTranslateNodeStatement : Prop :=
  csTranslateConvStatement → csTranslateMatrixStatement →
  ∀ {d : Dim} {L : Side}, distOK d L → SpectrumFacts d L →
    ∀ N : Node d L, covariant (result N)

def csAtOriginStatement : Prop :=
  ∀ {p : Parameters} {d : Dim} {L : Side}, distOK d L → auxFacts p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (n : ℕ) (G : Field d L),
      FieldFirst n G → covariant G → avg p i B G = expect p i B (fun σ => G σ 0)

def csPinnedNodeStatement : Prop :=
  ∀ {p : Parameters} {d : Dim} {L : Side}, distOK d L → SpectrumFacts d L → auxFacts p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (F : Form d L) (N : Node d L)
      (r : Torus d L) (n v R S : ℕ), F.Valid n S → N.OK r n v R →
      atNode p i B F.value N = N.pin p i B F

end Parisi
