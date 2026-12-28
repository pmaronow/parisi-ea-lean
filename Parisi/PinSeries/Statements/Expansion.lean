module
public import Parisi.PinSeries.Statements.Common
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def PsESingletonStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))) (B : Finset (Torus d L)),
    0 < G.toMeasure.real (pinEvent B) → ∀ u : Spin (Torus d L),
      (if u ∈ pinEvent B then G.toMeasure.real {u} else 0) =
        G.toMeasure.real (pinEvent B) * (pinned G B).toMeasure.real {u}

def PsEMassStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G H : Law (Spin (Torus d L))) (B : Finset (Torus d L)) (a : ℝ),
    (∀ u : Spin (Torus d L), (if u ∈ pinEvent B then G.toMeasure.real {u} else 0) =
      a * H.toMeasure.real {u}) →
    ∀ (n : ℕ) (v : Fin n → Spin (Torus d L)),
      hits n 0 B (fill n v) * (∏ j, G.toMeasure.real {v j}) =
        a ^ n * ∏ j, H.toMeasure.real {v j}

def PsEPrefixStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))) (B : Finset (Torus d L)),
    0 < G.toMeasure.real (pinEvent B) → ∀ (n : ℕ) (U : Test d L), First n U →
      psEval G (fun σ => hits n 0 B σ * U σ) =
        G.toMeasure.real (pinEvent B) ^ n * psEval (pinned G B) U

def PsEPinnedStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))) (B : Finset (Torus d L)),
    0 < G.toMeasure.real (pinEvent B) → ∀ (n : ℕ) (U : Test d L), First n U →
      psEval (pinned G B) U = Real.rpow (G.toMeasure.real (pinEvent B)) (-(n:ℝ)) *
        psEval G (fun σ => hits n 0 B σ * U σ)

def psEMisses (B : Finset (Torus d L)) {k : ℕ} (v : Fin k → Spin (Torus d L)) : ℝ :=
  if ∀ j, v j ∉ pinEvent B then 1 else 0

def PsEFreshStatement : Prop :=
  ReplicasStatement →
  ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))) (B : Finset (Torus d L)) (n k : ℕ),
    let r := fun j : Fin k => n + j.val
    Integrable (fun σ => psEMisses B (sampleAt σ r)) (replicas G).toMeasure ∧
      replicaEval G r (psEMisses B) = (1 - G.toMeasure.real (pinEvent B)) ^ k

def PsEBlocksStatement : Prop :=
  ReplicasStatement →
  ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))) (B : Finset (Torus d L))
    (n k : ℕ) (U : Test d L), First n U →
    let r := fun j : Fin k => n + j.val
    Integrable (fun σ => hits n 0 B σ * U σ) (replicas G).toMeasure →
    Integrable (fun σ => psEMisses B (sampleAt σ r)) (replicas G).toMeasure →
    replicaEval G r (psEMisses B) = (1 - G.toMeasure.real (pinEvent B)) ^ k →
      psEval G (fun σ => hits n k B σ * U σ) =
        (1 - G.toMeasure.real (pinEvent B)) ^ k *
          psEval G (fun σ => hits n 0 B σ * U σ)

def PsEFailureLawStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))) (B : Finset (Torus d L))
    (n k : ℕ) (U : Test d L), First n U →
      psEval G (fun σ => hits n k B σ * U σ) =
        (1 - G.toMeasure.real (pinEvent B)) ^ k *
          psEval G (fun σ => hits n 0 B σ * U σ)

def PsEBinomialStatement : Prop :=
  ∀ (n : ℕ) (a c : ℝ), 1 ≤ n → 0 < a → a ≤ 1 →
    HasSum (fun k => bin n k * ((1 - a)^k * (a^n * c))) c

def PsEPointSeriesStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))) (B : Finset (Torus d L)),
    0 < G.toMeasure.real (pinEvent B) → ∀ (n : ℕ) (U : Test d L), 1 ≤ n → First n U →
    HasSum (fun k => bin n k * psEval G (fun σ => hits n k B σ * U σ)) (psEval (pinned G B) U)

def PsEAverageStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (u v : ℕ → X → ℝ) (f g : X → ℝ),
    (∀ k, Integrable (u k) μ) → (∀ k, Integrable (v k) μ) →
    Integrable f μ → Integrable g μ →
    (∀ k ω, |u k ω| ≤ v k ω) →
    (∀ ω, HasSum (fun k => bin n k * u k ω) (f ω)) →
    (∀ ω, HasSum (fun k => bin n k * v k ω) (g ω)) →
    HasSum (fun k => bin n k * ∫ ω, u k ω ∂μ) (∫ ω, f ω ∂μ)

def PsEIndicatorStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))) (B : Finset (Torus d L))
    (n k : ℕ) (U : Test d L), Integrable U (replicas G).toMeasure →
    Integrable (fun σ => hits n k B σ * U σ) (replicas G).toMeasure →
    |psEval G (fun σ => hits n k B σ * U σ)| ≤
      psEval G (fun σ => hits n k B σ * |U σ|) ∧
    ((∀ σ, 0 ≤ U σ) → psEval G (fun σ => hits n k B σ * U σ) ≤ psEval G U)

def PsEExponentialStatement : Prop :=
  ∀ (a q : ℝ) (k : ℕ), 0 < a → a ≤ 1 → 1 ≤ q →
    (1 - a)^k * Real.rpow (((1 + (k:ℝ)) * a) / q) q ≤ 1

def PsEPolynomialStatement : Prop :=
  ∀ (C a q : ℝ) (k : ℕ), 1 ≤ C → 0 < a → 1 ≤ q →
    (1 - a)^k * Real.rpow (((1 + (k:ℝ)) * a) / q) q ≤ 1 →
    (1 - a)^k ≤ (Real.rpow (C*q) q * Real.rpow (1 + (k:ℝ)) (-q)) * Real.rpow a (-q)

def PsEIntegrateTailStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (C q : ℝ) (b n k : ℕ) (w : ℝ)
    (u v : X → ℝ), 1 ≤ C → 1 ≤ q → Integrable u μ → Integrable v μ →
    (∀ ω, u ω ≤ (Real.rpow (C*q) q * Real.rpow (1 + (k:ℝ)) (-q)) * v ω) →
    (∫ ω, v ω ∂μ) ≤ pinCost C b n q * w →
    (∫ ω, u ω ∂μ) ≤ tailCost C b n k q * w

def PsEOrderStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))) (B : Finset (Torus d L))
    (n k : ℕ) (U : Test d L), First n U →
    |psEval G (fun σ => hits n k B σ * U σ)| ≤
      psEval G (fun σ => hits n k B σ * |U σ|) ∧
    ((∀ σ, 0 ≤ U σ) → psEval G (fun σ => hits n k B σ * U σ) ≤ psEval G U)

def PsEPointDecayStatement : Prop :=
  ∀ (C : ℝ), 1 ≤ C → ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L)))
    (B : Finset (Torus d L)), 0 < G.toMeasure.real (pinEvent B) →
    ∀ (n k : ℕ) (U : Test d L), First n U → (∀ σ, 0 ≤ U σ) → ∀ q : ℝ, 1 ≤ q →
      psEval G (fun σ => hits n k B σ * U σ) ≤
        (Real.rpow (C*q) q * Real.rpow (1 + (k:ℝ)) (-q)) *
          (Real.rpow (G.toMeasure.real (pinEvent B)) (-q) * psEval G U)

def PsESeriesStatement : Prop := ∀ p : Parameters, psExpansion p

def PsEDecayStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → psInverse p C → psDecay p C

def PsEUpperStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), psInverse p C → psUpper p C

def PsEDropStatement : Prop := ∀ p : Parameters, psDrop p

def PsExpansionLeavesStatement : Prop :=
  PsESingletonStatement ∧ PsEMassStatement ∧ PsEFreshStatement ∧ PsEBlocksStatement ∧
  PsEBinomialStatement ∧ PsEAverageStatement ∧ PsEIndicatorStatement ∧
  PsEExponentialStatement ∧ PsEPolynomialStatement ∧ PsEIntegrateTailStatement

def PsExpansionStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → psInverse p C →
    psExpansion p ∧ psDecay p C ∧ psUpper p C ∧ psDrop p

def PsExpansionResultsStatement : Prop :=
  PsEPinnedStatement ∧ PsExpansionStatement

end Parisi
