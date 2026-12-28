module
public import Parisi.MomentBound.Statements.Rows
public import Parisi.MomentBound.Statements.Law

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def mbM (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ) : ℝ :=
  rowMoment p i m (unit d L)

def mbLoss (d : Dim) (m : ℕ) (M : ℝ) : ℝ :=
  Real.rpow M (1 - 1 / (m:ℝ)) + (1 / (d.val:ℝ))^(2*m-2)

def mbAt (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ) : Prop :=
  ∀ x, expect p i ∅ (fun σ => |mbX d L σ x|^(2*m)) = mbM p d L i m

def mbOsc (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ) : Prop :=
  osc p i (mbPower d L m) ≤
    128^m * Real.rpow d.val ((-1:ℝ)/2) * mbLoss d m (mbM p d L i m)

def mbRms (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ) : Prop :=
  rms p i (mbPower d L m) ≤ 2^m * Real.sqrt (mbM p d L i m)

def MbFirstStatement : Prop :=
  ∀ d L, FieldFirst 2 (mbX d L) ∧ (∀ m, FieldFirst 2 (mbPower d L m)) ∧
    FieldFirst 2 (gradHi d L)

def MbAtStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ),
    auxFacts p d L → FieldFirst 2 (mbX d L) →
    (∀ σ x, mbX d L (move σ x) 0 = mbX d L σ x) → mbAt p d L i m

def MbJensenStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ),
    mbLaw p i (∅ : Finset (Torus d L)) → 4 ≤ m →
    ∀ U : Test d L, First 2 U →
    expect p i ∅ (fun σ => |U σ|^(2*m-2)) ≤
      Real.rpow (expect p i ∅ (fun σ => |U σ|^(2*m))) (1 - 1 / (m:ℝ))

def MbOscMeanStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ),
    mbLaw p i (∅ : Finset (Torus d L)) → FieldFirst 2 (mbX d L) →
    FieldFirst 2 (mbPower d L m) → mbPoint d L m →
    ∀ x s : Torus d L,
      expect p i ∅ (fun σ => Real.sqrt (∑ y, mbChange (mbPower d L m) σ x s y ^ 2)) ≤
        128^m * Real.rpow d.val ((-1:ℝ)/2) *
          (expect p i ∅ (fun σ => |mbX d L σ x|^(2*m-2)) + (1 / (d.val:ℝ))^(2*m-2))

def MbMeanStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Torus d L → ℝ) (B : ℝ), (∀ x, a x ≤ B) → mean a ≤ B

def MbRmsMeanStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ),
    mbLaw p i (∅ : Finset (Torus d L)) → FieldFirst 2 (mbX d L) →
    (∀ σ x, |mbX d L σ x| ≤ 2) → 4 ≤ m → mbAt p d L i m →
    ∀ x, expect p i ∅ (fun σ => (mbPower d L m σ x)^2) ≤ (2^m:ℝ)^2 * mbM p d L i m

def MbOscStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ),
    auxFacts p d L → 4 ≤ m → mbOsc p d L i m

def MbRmsStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ),
    auxFacts p d L → 4 ≤ m → mbRms p d L i m

def mbTests (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ) : Prop :=
  mbAt p d L i m ∧ 0 ≤ mbM p d L i m ∧ mbOsc p d L i m ∧ mbRms p d L i m

def MbTestsStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ),
    auxFacts p d L → 4 ≤ m → mbTests p d L i m

end Parisi
