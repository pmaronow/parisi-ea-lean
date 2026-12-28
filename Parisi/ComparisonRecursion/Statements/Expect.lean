module
public import Parisi.Spatial.Interface

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

def CRFactorStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (F : Test d L), First n F →
    (∃ f : ((Finset.range n) → Spin (Torus d L)) → ℝ,
      ∀ σ : Config d L, F σ = f ((Finset.range n).restrict σ)) ∧
    Measurable F ∧ ∃ C : ℝ, ∀ σ, |F σ| ≤ C

def CRIidStatement : Prop :=
  CRFactorStatement → ∀ (d : Dim) (L : Side) (n : ℕ) (F : Test d L), First n F →
    Measurable (fun G : Law (Spin (Torus d L)) =>
      ∫ σ, F σ ∂(replicas G).toMeasure)

variable {d : Dim} {L : Side}

def crAvg (p : Parameters) (K : Mat d L) (i : System) (B : Finset (Torus d L))
    (F : Test d L) : ℝ :=
  markedAverage p K (amp d L i ∅) B (fun _ => F)

def crIntegrable (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (K : Mat d L) (i : System) (B : Finset (Torus d L)) (n : ℕ) (F : Test d L),
    First n F →
    let G := (auxSpin p K (amp d L i ∅)).conditionPlus B
    (∀ ω, Integrable F (replicas (G ω)).toMeasure) ∧
      Integrable (fun ω => ∫ σ, F σ ∂(replicas (G ω)).toMeasure) (ambient d L)

def CRIntegrableStatement : Prop :=
  CRFactorStatement → CRIidStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L → crIntegrable p d L

structure CRLaw (E : Test d L → ℝ) : Prop where
  scale : ∀ (n : ℕ) (a : ℝ) (F : Test d L), First n F → E (fun σ => a * F σ) = a * E F
  add : ∀ (n : ℕ) (F G : Test d L), First n F → First n G →
    E (fun σ => F σ + G σ) = E F + E G
  sum : ∀ (ι : Type) (s : Finset ι) (n : ℕ) (F : ι → Test d L),
    (∀ j ∈ s, First n (F j)) → E (fun σ => ∑ j ∈ s, F j σ) = ∑ j ∈ s, E (F j)
  dom : ∀ (n : ℕ) (F G : Test d L), First n F → First n G → (∀ σ, |F σ| ≤ G σ) →
    |E F| ≤ E G
  unit : ∀ (n : ℕ) (F : Test d L), First n F → UnitTest F → |E F| ≤ 1

def crLaws (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (K : Mat d L) (i : System) (B : Finset (Torus d L)), CRLaw (crAvg p K i B)

def CRAlgebraStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), crIntegrable p d L → crLaws p d L

def CRLawsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    crIntegrable p d L ∧ crLaws p d L

def crDiff (p : Parameters) (B : Finset (Torus d L)) (F : Test d L) : ℝ :=
  expect p .original B F - expect p .auxiliary B F

def crSup (p : Parameters) (B : Finset (Torus d L)) : Prop :=
  discrepancyFacts p B ∧ ∀ (n v R : ℕ) (a : ℝ),
    (∀ F : Test d L, AdmissibleTest n v R F → |crDiff p B F| ≤ a) →
    discrepancy p B n v R ≤ a

def CRSupremumStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    (∀ i, CRLaw (expect p i B)) → crSup p B

def CRLocalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    (∀ i, CRLaw (expect p i B)) → discrepancyFacts p B →
    ∀ (n v R : ℕ) (F : Form d L), F.Valid n R → F.width ≤ v →
      |crDiff p B (fun σ => F.value σ 0)| ≤ F.mass * discrepancy p B n v R

structure CRBase (p : Parameters) (d : Dim) (L : Side) : Prop where
  aux : auxFacts p d L
  integrable : crIntegrable p d L
  laws : crLaws p d L
  grad : ∀ i, 0 ≤ g p d L i
  sup : ∀ B : Finset (Torus d L), crSup p B
  correction : ∀ (B : Finset (Torus d L)) (n v R : ℕ) (F : Form d L),
    F.Valid n R → F.width ≤ v →
      |crDiff p B (fun σ => F.value σ 0)| ≤ F.mass * discrepancy p B n v R

def CRBaseStatement : Prop :=
  AuxKernelStatement → ∀ (p : Parameters) (d : Dim) (L : Side), CRBase p d L

end Parisi
