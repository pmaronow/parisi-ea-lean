module
public import Parisi.Spatial.Series

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def psEval (G : Law (Spin (Torus d L))) (U : Test d L) : ℝ :=
  ∫ σ, U σ ∂(replicas G).toMeasure

def PsOriginStatement : Prop :=
  ∀ (d : Dim) (L : Side), unit d L ≠ 0 ∧
    ∀ (p : Parameters) (i : System) (B : Finset (Torus d L))
      (x s : Torus d L) (U : Test d L), along p i B x s U 0 = expect p i B U

def PsTupleStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (U : Test d L), First n U →
    ∀ G : Law (Spin (Torus d L)), psEval G U =
      ∑ v : Fin n → Spin (Torus d L), U (fill n v) *
        ∏ j, G.toMeasure.real {v j}

def PsTestStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (U : Test d L), First n U →
    Measurable U ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ σ, |U σ| ≤ M) ∧
      (∀ G : Law (Spin (Torus d L)), Integrable U (replicas G).toMeasure) ∧
      Measurable (fun G : Law (Spin (Torus d L)) => psEval G U)

def PsSupportStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (U : Test d L), First n U →
    First n (fun σ => |U σ|) ∧ ∀ (B : Finset (Torus d L)) (k : ℕ),
      First (n+k) (fun σ => hits n k B σ * U σ)

def PsAmbientStatement : Prop :=
  ∀ (d : Dim) (L : Side), IsProbabilityMeasure (ambient d L) ∧
    (∀ G : Law (Spin (Torus d L)), pinned G ∅ = G) ∧
    ∀ (p : Parameters) (K : Mat d L) (a : Vec d L) (B : Finset (Torus d L))
      (n : ℕ) (U : Test d L), First n U →
        Integrable (fun ω => psEval ((auxSpin p K a).conditionPlus B ω) U) (ambient d L)

def PsBasicsStatement : Prop :=
  PsOriginStatement ∧ PsTupleStatement ∧ PsTestStatement ∧ PsSupportStatement ∧ PsAmbientStatement

def PsBinBoundStatement : Prop :=
  ∀ n k : ℕ, 1 ≤ n → bin n k ≤ (1 + (k:ℝ))^(n-1)

def psInverse (p : Parameters) (C : ℝ) : Prop :=
  ∀ (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)) (n : ℕ) (U : Test d L),
    1 ≤ n → First n U →
    ∀ x s : Torus d L, s ≠ 0 → ∀ θ ∈ Icc (0:ℝ) 1,
      (∀ σ, 0 ≤ U σ) → ∀ q : ℝ, 0 ≤ q →
        Integrable (negMomentTerm p i B x s θ q U) (ambient d L) ∧
        (∫ env, negMomentTerm p i B x s θ q U env ∂ambient d L)
          ≤ pinCost C B.card n q * along p i ∅ x s U θ

def psExterior (p : Parameters) (C : ℝ) : Prop :=
  ∀ (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)) (n : ℕ) (U : Test d L),
    1 ≤ n → First n U →
    ∀ x s : Torus d L, s ≠ 0 → ∀ θ ∈ Icc (0:ℝ) 1,
      eligible n U B →
        (pinCost C B.card n 0)⁻¹ * along p i ∅ x s U θ ≤ along p i B x s U θ ∧
          along p i B x s U θ ≤ pinCost C B.card n 0 * along p i ∅ x s U θ

def psExpansion (p : Parameters) : Prop :=
  ∀ (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)) (n : ℕ) (U : Test d L),
    1 ≤ n → First n U →
    ∀ x s : Torus d L, s ≠ 0 → ∀ θ ∈ Icc (0:ℝ) 1,
      HasSum (fun k => bin n k * along p i ∅ x s (fun σ => hits n k B σ * U σ) θ)
        (along p i B x s U θ)

def psDerivatives (p : Parameters) : Prop :=
  ∀ (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)) (n : ℕ) (U : Test d L),
    1 ≤ n → First n U →
    ∀ x s : Torus d L, s ≠ 0 → ∀ θ ∈ Icc (0:ℝ) 1,
      ∀ j : ℕ, HasSum (fun k => bin n k * iteratedDerivWithin j
        (along p i ∅ x s (fun σ => hits n k B σ * U σ)) (Icc 0 1) θ)
          (iteratedDerivWithin j (along p i B x s U) (Icc 0 1) θ)

def psDecay (p : Parameters) (C : ℝ) : Prop :=
  ∀ (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)) (n : ℕ) (U : Test d L),
    1 ≤ n → First n U →
    ∀ x s : Torus d L, s ≠ 0 → ∀ θ ∈ Icc (0:ℝ) 1,
      ∀ k : ℕ, ∀ q : ℝ, 1 ≤ q →
        along p i ∅ x s (fun σ => hits n k B σ * |U σ|) θ ≤
          tailCost C B.card n k q * along p i ∅ x s (fun σ => |U σ|) θ

def psUpper (p : Parameters) (C : ℝ) : Prop :=
  ∀ (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)) (n : ℕ) (U : Test d L),
    1 ≤ n → First n U →
      (∀ σ, 0 ≤ U σ) → expect p i B U ≤ pinCost C B.card n n * expect p i ∅ U

def psDrop (p : Parameters) : Prop :=
  ∀ (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)) (n : ℕ) (U : Test d L),
    1 ≤ n → First n U →
      ∀ k, expect p i ∅ (fun σ => hits n k B σ * |U σ|) ≤ expect p i ∅ (fun σ => |U σ|)

def psGrowing (p : Parameters) (C : ℝ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ D : ℝ, 0 < D ∧
    ∀ (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L)) (m n : ℕ),
      regime d A m B.card n → pinSumFacts p C D i B A m n

def PsComparisonStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 1 ≤ C ∧ psInverse p C ∧ psExterior p C

end Parisi
