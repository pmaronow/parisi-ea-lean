module
public import Parisi.Spatial.Transfer

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Parisi.Spatial

variable {d : Dim} {L : Side}

def eligible (n : ℕ) (F : Test d L) (B : Finset (Torus d L)) : Prop :=
  First n F ∧ (∀ σ, 0 ≤ F σ) ∧ AtSites n Bᶜ F

def hits (n k : ℕ) (B : Finset (Torus d L)) : Test d L := fun σ =>
  if (∀ j < n, σ j ∈ pinEvent B) ∧ (∀ j < k, σ (n+j) ∉ pinEvent B) then 1 else 0

def bin (n k : ℕ) : ℝ := ((n + k - 1).choose k : ℝ)

def negMomentTerm (p : Parameters) (i : System) (B : Finset (Torus d L))
    (x s : Torus d L) (θ q : ℝ) (U : Test d L) (env : Env d L) : ℝ :=
  let G := (auxSpin p (swappedProfile x s θ) (amp d L i ∅)).realized env
  Real.rpow (G.toMeasure.real (pinEvent B)) (-q) *
    ∫ σ, U σ ∂(replicas G).toMeasure

def pinCost (C : ℝ) (b n : ℕ) (q : ℝ) : ℝ :=
  Real.exp (C * b * ((n:ℝ) + q + 1)^2)

def tailCost (C : ℝ) (b n k : ℕ) (q : ℝ) : ℝ :=
  Real.rpow (C*q) q * pinCost C b n q * Real.rpow (1 + (k:ℝ)) (-q)

def pinWeight (C : ℝ) (b A m n k : ℕ) : ℝ :=
  min 1 (tailCost C b n k (100 * (A:ℝ) * m^6))

def pinLaw (p : Parameters) (C : ℝ) (i : System) (B : Finset (Torus d L)) : Prop :=
  ∀ (n : ℕ) (U : Test d L), 1 ≤ n → First n U →
    ∀ x s : Torus d L, s ≠ 0 → ∀ θ ∈ Icc (0:ℝ) 1,
      ((∀ σ, 0 ≤ U σ) → ∀ q : ℝ, 0 ≤ q →
        Integrable (negMomentTerm p i B x s θ q U) (ambient d L) ∧
        (∫ env, negMomentTerm p i B x s θ q U env ∂ambient d L)
          ≤ pinCost C B.card n q * along p i ∅ x s U θ) ∧
      (eligible n U B →
        (pinCost C B.card n 0)⁻¹ * along p i ∅ x s U θ ≤ along p i B x s U θ ∧
          along p i B x s U θ ≤ pinCost C B.card n 0 * along p i ∅ x s U θ) ∧
      (∀ j : ℕ, HasSum (fun k => bin n k * iteratedDerivWithin j
        (along p i ∅ x s (fun σ => hits n k B σ * U σ)) (Icc 0 1) θ)
          (iteratedDerivWithin j (along p i B x s U) (Icc 0 1) θ)) ∧
      (∀ k : ℕ, ∀ q : ℝ, 1 ≤ q →
        along p i ∅ x s (fun σ => hits n k B σ * |U σ|) θ ≤
          tailCost C B.card n k q * along p i ∅ x s (fun σ => |U σ|) θ)

def regime (d : Dim) (A m b n : ℕ) : Prop :=
  1 ≤ A ∧ 4 ≤ m ∧ 1 ≤ n ∧ (m:ℝ)^20 ≤ A * Real.log d.val ∧
  n ≤ A*m^4 ∧ b ≤ A*m^8

def extended (d : Dim) (A m b n v R : ℕ) : Prop :=
  regime d A m b n ∧ 1 ≤ v ∧ v ≤ A*m^4 ∧ Real.log (2 + (R:ℝ)) ≤ (A:ℝ)*m^3

def budget (d : Dim) (C : ℝ) (m : ℕ) : ℝ := Real.rpow d.val (C / m)

def pinSumFacts (p : Parameters) (C D : ℝ) (i : System)
    (B : Finset (Torus d L)) (A m n : ℕ) : Prop :=
  (∀ U : Test d L, First n U → (∀ σ, 0 ≤ U σ) →
    expect p i B U ≤ budget d D m * expect p i ∅ U) ∧
  (∀ U : Test d L, First n U → ∀ k, expect p i ∅ (fun σ => hits n k B σ * |U σ|) ≤
    pinWeight C B.card A m n k * expect p i ∅ (fun σ => |U σ|)) ∧
  let term := fun k : ℕ => bin n k * ((k:ℝ) + A * m^8)^(A*m^3) *
    Real.rpow (pinWeight C B.card A m n k) ((1:ℝ) / (m:ℝ)^2)
  Summable term ∧ (∑' k, term k) ≤ budget d D m

def taylorTail (p : Parameters) (i : System) (m : ℕ) (x s : Torus d L)
    (U : Test d L) : ℝ :=
  along p i ∅ x s U 1 -
    ∑ j ∈ Finset.range (2*m), iteratedDerivWithin j (along p i ∅ x s U) (Icc 0 1) 0 /
      j.factorial

end Parisi.Spatial
