module
public import Parisi.AuxLevel.Statements.Observables

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

def alB (p : Parameters) (d : Dim) (L : Side) (k : ℕ) : ℝ :=
  pathMean (d := d) (L := L) p 1 (alSquare p k)
def alS (p : Parameters) (d : Dim) (L : Side) (k : ℕ) : ℝ :=
  pathMean (d := d) (L := L) p 1 (alCov p k)
def alA (p : Parameters) (d : Dim) (L : Side) (k : ℕ) : ℝ :=
  pathMean (d := d) (L := L) p 1 (alHess p k)
def alC (p : Parameters) (d : Dim) (L : Side) (j k : ℕ) : ℝ :=
  pathMean (d := d) (L := L) p 1 (alCross p j k)
def alE (p : Parameters) (d : Dim) (L : Side) (j k : ℕ) : ℝ :=
  pathMean (d := d) (L := L) p 1 (alNoise p j k)
def alM (p : Parameters) (d : Dim) (L : Side) (j : ℕ) : ℝ :=
  pathMean (d := d) (L := L) p 1 (alEdge p j)

def alUnit (p : Parameters) (d : Dim) (L : Side) : Prop :=
  pathMean p 1 (fun (_ : ALInput d L) _ => 1) = 1

def ALMeanBoundStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), alUnit p d L → alCompare p d L →
    ∀ F : ALTest d L, alInt p F → alInt p (fun (_ : ALInput d L) _ => 1) →
    (∀ z σ, 0 ≤ F z σ ∧ F z σ ≤ alN d L) →
    0 ≤ pathMean p 1 F ∧ pathMean p 1 F ≤ alN d L

def ALQuadraticStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v w : Vec d L) (t : ℝ),
    0 ≤ t^2 * sizeSq v + (2*t) * ip v w + 1 * sizeSq w

def ALDiscriminantStatement : Prop :=
  ∀ (N ρ B E V : ℝ), 0 < N → B ≤ N → V ≤ 2*N*ρ →
    (∀ t : ℝ, 0 ≤ t^2 * B + (2*t) * E + 1 * V) → E^2 ≤ 2 * N^2 * ρ

def ALScaleErrorStatement : Prop :=
  ∀ (d : Dim) (L : Side) (E : ℝ), 0 < delta d → E^2 ≤ 2 * (alN d L)^2 * rho d L →
    |(levels d : ℝ) * (E / Real.sqrt (delta d))| ≤ alN d L * alErr d L

def alErrors (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ k ∈ Finset.Icc 1 (depth d), ∀ j ≤ depth d,
    |(levels d : ℝ) * (alE p d L j k / Real.sqrt (delta d))| ≤ alN d L * alErr d L

def alSquares (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ j ≤ depth d, 0 ≤ alB p d L j ∧ alB p d L j ≤ alN d L

def ALSquaresStatement : Prop :=
  ∀ p d L, pathFacts p d L → SpectrumFacts d L → ALIntegrals p d L →
    alUnit p d L → alSquares p d L

def ALErrorsStatement : Prop :=
  ∀ p d L, pathFacts p d L → auxFacts p d L → ALIntegrals p d L →
    alSquares p d L → alErrors p d L

def alAdjacent (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ j < depth d, alC p d L j (j+1) ≤ alN d L * alErr d L

def ALAdjacentStatement : Prop :=
  ∀ p d L, isolatedLevel p d L → alErrors p d L → alAdjacent p d L

def ALEdgePointStatement : Prop :=
  ∀ p d L, SpectrumFacts d L → ∀ j (z : ALInput d L) σ,
    1 * alSquare p j z σ + 1 * alSquare p (j+1) z σ +
      (-2) * alCross p j (j+1) z σ ≤ alEdge p j z σ

def ALCombinationStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (F G H : ALTest d L), alInt p F → alInt p G →
    alInt p H → ∀ a b c : ℝ, alInt p (fun z σ => a * F z σ + b * G z σ + c * H z σ)

def ALEdgeArithmeticStatement : Prop :=
  ∀ a b c m R : ℝ, 1*a + 1*b + (-2)*c ≤ m → c ≤ R → a+b ≤ m + 2*R

def alEdges (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ j < depth d, alB p d L j + alB p d L (j+1) ≤ alM p d L j + 2 * (alN d L * alErr d L)

def ALEdgesStatement : Prop :=
  ∀ p d L, SpectrumFacts d L → ALIntegrals p d L → alAdjacent p d L → alEdges p d L

def ALEndpointsStatement : Prop :=
  ∀ (n : ℕ) (b m : ℕ → ℝ) (N R : ℝ), 1 ≤ n → 0 ≤ R →
    (∀ j ≤ n, 0 ≤ b j) → (∑ j ∈ Finset.range n, m j) ≤ N →
    (∀ j < n, b j + b (j+1) ≤ m j + 2 * R) →
    (∑ j ∈ Finset.range (n+1), b j) ≤ N + 2 * ((n+1 : ℕ) : ℝ) * R

def alTotal (p : Parameters) (d : Dim) (L : Side) : Prop :=
  (∑ j ∈ Finset.range (levels d), alB p d L j) ≤
    alN d L + 2 * (levels d : ℝ) * (alN d L * alErr d L)

def ALTotalStatement : Prop :=
  ∀ p d L, pathFacts p d L → 1 ≤ depth d → alSquares p d L → alEdges p d L →
    alTotal p d L

def ALTraceMeanStatement : Prop :=
  ∀ p d L, alCompare p d L → ALIntegrals p d L → alTraceOrder p d L →
    ∀ k ≤ depth d, alS p d L k ≤ levels d * alA p d L k

def ALDiagonalStatement : Prop :=
  ∀ p d L, isolatedLevel p d L → alErrors p d L →
    (∀ k ≤ depth d, alS p d L k ≤ levels d * alA p d L k) →
    ∀ k ∈ Finset.Icc 1 (depth d), alS p d L k ≤ alB p d L k + alN d L * alErr d L

def ALEnergySplitStatement : Prop :=
  ∀ p d L, alLinear p d L → ALIntegrals p d L →
    ∀ k ≤ depth d, alEnergy p d L k = alB p d L k + alS p d L k

def ALTraceSumStatement : Prop :=
  ∀ (n : ℕ) (b s e : ℕ → ℝ) (N R : ℝ), 0 ≤ R → 0 ≤ b 0 → s 0 ≤ N →
    (∀ k ∈ Finset.Icc 1 n, s k ≤ b k + R) →
    (∀ k ≤ n, e k = b k + s k) →
    (∑ k ∈ Finset.range (n+1), e k) ≤
      2 * (∑ k ∈ Finset.range (n+1), b k) + N + ((n+1 : ℕ) : ℝ) * R

def ALNormalizeStatement : Prop :=
  ∀ r N h B E : ℝ, 0 < r → 0 < N → B ≤ N + 2 * r * (N * h) →
    E ≤ 2 * B + N + r * (N * h) → E / r / N ≤ 3 / r + 5 * h

def alTraceTotal (p : Parameters) (d : Dim) (L : Side) : Prop :=
  (∑ k ∈ Finset.range (levels d), alEnergy p d L k) ≤
    2 * (∑ k ∈ Finset.range (levels d), alB p d L k) + alN d L +
    (levels d : ℝ) * (alN d L * alErr d L)

def ALTraceTotalStatement : Prop :=
  ∀ p d L, pathFacts p d L → SpectrumFacts d L → alUnit p d L → ALIntegrals p d L →
    isolatedLevel p d L → alSquares p d L → alErrors p d L → alTraceTotal p d L

end Parisi
