module
public import Parisi.Spatial.Iteration

@[expose] public section
noncomputable section
namespace Parisi
open Spatial MeasureTheory

abbrev OETuple (d : Dim) (L : Side) (k : ℕ) :=
  ↥(Finset.range k) → Spin (Torus d L)

variable {d : Dim} {L : Side} {k : ℕ}

def oeExtend (u : OETuple d L k) : Config d L :=
  fun a => if h : a ∈ Finset.range k then u ⟨a,h⟩ else fun _ => false

def oeWeight (G : Law (Spin (Torus d L))) (u : OETuple d L k) : ℝ :=
  ∏ a, G.toMeasure.real {u a}

def oeLaw (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (i : System) (B : Finset (Torus d L)) (n : ℕ), ∃ q : OETuple d L n → ℝ,
    (∀ u, 0 ≤ q u) ∧
    ∀ f : Test d L, First n f → expect p i B f = ∑ u, q u * f (oeExtend u)

def oeCylinderStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (f : Test d L), First n f →
    Measurable f ∧ ∀ G : Law (Spin (Torus d L)),
      Integrable f (replicas G).toMeasure ∧
      (∫ σ, f σ ∂(replicas G).toMeasure) =
        ∑ u : OETuple d L n, oeWeight G u * f (oeExtend u)

def oeWeightIntegralStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (G : Env d L → Law (Spin (Torus d L))),
    Measurable G → ∀ u : OETuple d L n,
      (∀ ω, 0 ≤ oeWeight (G ω) u) ∧ Measurable (fun ω => oeWeight (G ω) u) ∧
      Integrable (fun ω => oeWeight (G ω) u) (ambient d L)

def oeOuterStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (G : Env d L → Law (Spin (Torus d L)))
    (f : Test d L),
    Measurable f → (∀ ω, Integrable f (replicas (G ω)).toMeasure) →
    (∀ u : OETuple d L n, Measurable (fun ω => oeWeight (G ω) u) ∧
      Integrable (fun ω => oeWeight (G ω) u) (ambient d L)) →
    (∀ ω, (∫ σ, f σ ∂(replicas (G ω)).toMeasure) =
      ∑ u : OETuple d L n, oeWeight (G ω) u * f (oeExtend u)) →
    let I := fun ω => ∫ σ, f σ ∂(replicas (G ω)).toMeasure
    Measurable I ∧ Integrable I (ambient d L) ∧
      (∫ ω, I ω ∂ambient d L) = ∑ u : OETuple d L n,
        (∫ ω, oeWeight (G ω) u ∂ambient d L) * f (oeExtend u)

def oeLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L → oeLaw p d L

def oeFormFirstStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Form d L) (n R : ℕ), G.Valid n R → FieldFirst n G.value

def oeShiftFirstStatement : Prop :=
  ∀ (d : Dim) (L : Side) (S : Shift d L) (r : Torus d L) (n R : ℕ),
    S.OK r n R → FieldFirst n S.field

def oeMatrixFirstStatement : Prop :=
  ∀ (d : Dim) (L : Side) (J : Chain d L) (n : ℕ),
    (∀ G, Factor.mult G ∈ J → FieldFirst n G.value) →
    ∀ σ τ : Config d L, (∀ a < n, σ a = τ a) → matrix J σ false = matrix J τ false

def oeApplyFirstStatement : Prop :=
  ∀ (d : Dim) (L : Side) (J : Chain d L) (r : Torus d L) (n R : ℕ),
    chainOK J r n R → ∀ Z : Field d L, FieldFirst n Z → FieldFirst n (applyChain J Z)

end Parisi
