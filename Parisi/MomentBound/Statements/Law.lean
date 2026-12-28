module
public import Parisi.Spatial.Model

@[expose] public section
noncomputable section
namespace Parisi
open Spatial MeasureTheory

variable {d : Dim} {L : Side}

abbrev MbPair (d : Dim) (L : Side) := Spin (Torus d L) × Spin (Torus d L)

def mbFill (q : MbPair d L) : Config d L := fun j => if j = 0 then q.1 else q.2

def mbMass (G : Law (Spin (Torus d L))) (q : MbPair d L) : ℝ :=
  G.toMeasure.real {q.1} * G.toMeasure.real {q.2}

def mbG (p : Parameters) (i : System) (B : Finset (Torus d L)) :
    Env d L → Law (Spin (Torus d L)) :=
  (auxSpin p (torusK d L) (amp d L i ∅)).conditionPlus B

def mbWeight (p : Parameters) (i : System) (B : Finset (Torus d L)) (q : MbPair d L) : ℝ :=
  ∫ ω, mbMass (mbG p i B ω) q ∂ambient d L

def mbInner (d : Dim) (L : Side) : Prop :=
  ∀ (G : Law (Spin (Torus d L))) (U : Test d L), First 2 U →
    Measurable U ∧ Integrable U (replicas G).toMeasure ∧
    (∫ σ, U σ ∂(replicas G).toMeasure) = ∑ q, mbMass G q * U (mbFill q)

def mbAverage (p : Parameters) (i : System) (B : Finset (Torus d L)) : Prop :=
  ∀ (U : Test d L), First 2 U →
    Integrable (fun ω => ∫ σ, U σ ∂(replicas (mbG p i B ω)).toMeasure) (ambient d L) ∧
    expect p i B U = ∑ q, mbWeight p i B q * U (mbFill q)

def mbLaw (p : Parameters) (i : System) (B : Finset (Torus d L)) : Prop :=
  ∃ w : MbPair d L → ℝ, (∀ q, 0 ≤ w q) ∧ (∑ q, w q) = 1 ∧
    (∀ q, w q ≠ 0 → q.1 ∈ pinEvent B ∧ q.2 ∈ pinEvent B) ∧
    ∀ (U : Test d L), First 2 U → expect p i B U = ∑ q, w q * U (mbFill q)

def MbInnerStatement : Prop := ∀ d L, mbInner d L

def MbMassIntStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Env d L → Law (Spin (Torus d L))),
    Measurable G → ∀ q, Integrable (fun ω => mbMass (G ω) q) (ambient d L)

def MbAverageStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)),
    mbInner d L →
    (∀ q, Integrable (fun ω => mbMass (mbG p i B ω) q) (ambient d L)) → mbAverage p i B

def MbSupportStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))) (B : Finset (Torus d L)),
    0 < G.toMeasure.real (pinEvent B) →
    ∀ q : MbPair d L, mbMass (pinned G B) q ≠ 0 → q.1 ∈ pinEvent B ∧ q.2 ∈ pinEvent B

def MbLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (i : System) (B : Finset (Torus d L)), mbLaw p i B

end Parisi
