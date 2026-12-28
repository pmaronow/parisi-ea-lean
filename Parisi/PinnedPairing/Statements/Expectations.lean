module
public import Parisi.PinnedPairing.Statements.Nodes

@[expose] public section
noncomputable section
namespace Parisi
open Spatial MeasureTheory

variable {d : Dim} {L : Side}

def ppInner (U : Test d L) (G : Law (Spin (Torus d L))) : ℝ :=
  ∫ σ, U σ ∂(replicas G).toMeasure

def ppLaw (p : Parameters) (i : System) (B : Finset (Torus d L)) :=
  (auxSpin p (torusK d L) (amp d L i ∅)).conditionPlus B

def ppGood (p : Parameters) (i : System) (d : Dim) (L : Side) : Prop :=
  ∀ (B : Finset (Torus d L)) (n : ℕ) (U : Test d L), First n U →
    (∀ G : Law (Spin (Torus d L)), Integrable U (replicas G).toMeasure) ∧
    Integrable (fun ω => ppInner U (ppLaw p i B ω)) (ambient d L)

def ppTerm (p : Parameters) (i : System) (B : Finset (Torus d L))
    (n : ℕ) (U : Test d L) (k : ℕ) : ℝ :=
  expect p i ∅ (fun σ => hits n k B σ * U σ)

def ppCylinderStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n : ℕ) (U : Test d L), First n U →
    Measurable U ∧ (∃ M : ℝ, ∀ σ, |U σ| ≤ M) ∧ Measurable (ppInner U)

def ppIntegralsStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (B : Finset (Torus d L))
    (U : Test d L), auxFacts p d L → Measurable U → (∃ M : ℝ, ∀ σ, |U σ| ≤ M) →
    Measurable (ppInner U) →
    (∀ G : Law (Spin (Torus d L)), Integrable U (replicas G).toMeasure) ∧
    Integrable (fun ω => ppInner U (ppLaw p i B ω)) (ambient d L)

def ppMeanStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (n : ℕ) (Z : Field d L),
    ppGood p i d L → FieldFirst n Z →
    mean (fun x => expect p i ∅ (fun σ => Z σ x)) =
      expect p i ∅ (fun σ => mean (Z σ))

def ppTranslateStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (n : ℕ) (U : Test d L),
    auxFacts p d L → ppGeometry d L → First n U →
    ∀ x, expect p i ∅ (fun σ => U (move σ x)) = expect p i ∅ U

def ppOrbitStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (n : ℕ) (U : Test d L),
    auxFacts p d L → ppGeometry d L → ppGood p i d L → First n U →
    expect p i ∅ U = expect p i ∅ (fun σ => mean (fun x => U (move σ x)))

def ppCapStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (n : ℕ) (U : Test d L),
    ppGood p i d L → First n U → (∀ σ, mean (fun x => |U (move σ x)|) ≤ 2) →
    expect p i ∅ (fun σ => mean (fun x => |U (move σ x)|)) ≤ 2

def ppOddOriginStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (n : ℕ) (r : Torus d L)
    (U V : Test d L), auxFacts p d L → ppGeometry d L → ppGood p i d L →
    First n U → First n V → (∀ σ, V (flipped σ r) = -V σ) →
    expect p i ∅ (fun σ => U σ * V σ) =
      expect p i ∅ (fun σ => (U σ - U (flipped σ r)) / 2 * V σ)

def ppPairMeanStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (n : ℕ) (U : Test d L)
    (Z : Field d L) (a : ℝ), auxFacts p d L → ppGeometry d L → ppGood p i d L →
    First n U → FieldFirst n Z →
    (∀ σ, mean (fun x => U (move σ x)) = a * mean (Z σ)) →
    expect p i ∅ U = a * mean (fun x => expect p i ∅ (fun σ => Z σ x))

def ppAbsStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (n : ℕ) (U : Test d L),
    ppGood p i d L → First n U →
    |expect p i ∅ U| ≤ expect p i ∅ (fun σ => |U σ|)

def ppDecayStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (B : Finset (Torus d L))
    (C D : ℝ) (P m n : ℕ) (U : Test d L),
    0 < C → ppGood p i d L → pinSumFacts p C D i B P m n → First n U →
    expect p i ∅ (fun σ => |U σ|) ≤ 2 →
    ∀ k, |ppTerm p i B n U k| ≤ 2 * pinWeight C B.card P m n k

def ppSeriesStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (B : Finset (Torus d L))
    (C : ℝ) (n : ℕ) (U : Test d L), ppGeometry d L → pinLaw p C i B →
    1 ≤ n → First n U →
    HasSum (fun k => bin n k * ppTerm p i B n U k) (expect p i B U)

def ppLawsStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System),
    auxFacts p d L → ppGood p i d L

def ppBoundMeanStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (n : ℕ) (U : Test d L),
    auxFacts p d L → ppGeometry d L → ppGood p i d L → First n U →
    (∀ σ, mean (fun x => |U (move σ x)|) ≤ 2) →
    expect p i ∅ (fun σ => |U σ|) ≤ 2

end Parisi
