module
public import Parisi.ComparisonRecursion.Statements.Scale

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

structure CRMove (B : Finset (Torus d L)) (R : ℕ) (b s : Torus d L) : Prop where
  ne : s ≠ 0
  left : b ∉ B
  right : b+s ∉ B
  rb : radius b ≤ R
  rw : radius (b+s) ≤ R
  rs : radius s ≤ R+1
  rr : radius (b+b+s) ≤ R+1

def crRep (n v R : ℕ) (a : ℝ) (F : Test d L) : Prop :=
  ∃ G : Form d L, G.Valid n R ∧ G.width ≤ v ∧ G.mass ≤ a ∧ ∀ σ, G.value σ 0 = F σ

def CRRepLinearStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n v R : ℕ) (F G : Test d L) (a b t : ℝ),
    crRep n v R a F → crRep n v R b G →
    crRep n v R (a + |t| * b) (fun σ => F σ + t * G σ)

def CRRepSumStatement : Prop :=
  CRRepLinearStatement →
    ∀ (d : Dim) (L : Side) (n v R : ℕ) (a Y : ℝ), 0 ≤ a →
    ∀ (ι : Type) (I : Finset ι) (f : ι → Test d L) (t : ι → ℝ),
      (∀ z ∈ I, crRep n v R a (f z)) → (∑ z ∈ I, |t z|) ≤ Y →
      crRep n v R (Y*a) (fun σ => ∑ z ∈ I, t z * f z σ)

def CRRepMulStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n v w' R : ℕ) (F G : Test d L) (a b : ℝ),
    crRep n v R a F → crRep n w' R b G →
    crRep n (v+w') R (a*b) (fun σ => F σ * G σ)

def CRRepPadStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Test d L) (n v R n' v' R' : ℕ) (a a' : ℝ),
    crRep n v R a F → n ≤ n' → v ≤ v' → R ≤ R' → a ≤ a' → crRep n' v' R' a' F

def CRRepFirstStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n v R : ℕ) (a : ℝ) (F : Test d L),
    crRep n v R a F → First n F

def CRRepUnitStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n v R : ℕ) (a : ℝ) (F : Test d L), 0 < a →
    crRep n v R a F → ∃ G : Form d L, G.Small n R ∧ G.width ≤ v ∧
      ∀ σ, F σ = a * G.value σ 0

def CRPhiStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n R : ℕ) (a a' : ℕ) (b s : Torus d L),
    a < n → a' < n → radius b ≤ R → radius (b+s) ≤ R →
    crRep n 1 R 2 (fun σ => phiDiff s a a' σ b) ∧
    ∃ ψ : Form d L, ψ.Small n R ∧ ψ.width = 1 ∧ IsOdd (b+b+s) ψ.value ∧
      ∀ σ x, ψ.value σ x = phiDiff s a a' σ (x+b) / 2

def CRNeighborStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (n R : ℕ) (a a' : ℕ) (b : Torus d L),
    a < n → a' < n → radius b ≤ R →
    crRep n 1 (R+1) 1 (fun σ => act (torusK d L) (u σ a a') b)

def CRRowStatement : Prop :=
  ∀ (d : Dim) (L : Side), GeometryStatement →
    ∀ (n R a a' : ℕ) (B : Finset (Torus d L)) (b s : Torus d L),
    CRMove B R b s → a < n → a' < n →
    crRep n 1 (R+1) 4 (fun σ => row s a a' σ b)

def CRRowBuildStatement : Prop :=
  CRNeighborStatement → CRPhiStatement → CRRepLinearStatement →
  CRRepPadStatement → CRRowStatement

def crPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range k).product (Finset.range k)).filter (fun z => z.2 < z.1)

def crCoeff (p : Parameters) (k : ℕ) (z : ℕ × ℕ) : ℝ :=
  if z.1 < k then -p.t else if z.1 = k then p.t * k else
    if z.2 = k then -p.t * ((k+1).choose 2 : ℝ) else 0

def crJet (p : Parameters) (n : ℕ) (b s : Torus d L) (F : Test d L) : ℕ → Test d L
  | 0 => F
  | j+1 => fun σ => p.t * (crJet p n b s F j σ * score (n+2*j) b s σ)

def CRPairSumStatement : Prop :=
  ∀ (k : ℕ) (f : ℕ × ℕ → ℝ),
    (∑ z ∈ crPairs k, f z) = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, f (i,j)

def CRScoreIdentityStatement : Prop :=
  CRPairSumStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side) (k : ℕ) (b s : Torus d L) (σ : Config d L),
    p.t * score k b s σ =
      ∑ z ∈ crPairs (k+2), crCoeff p k z *
        (phiDiff s z.2 z.1 σ b * row s z.2 z.1 σ b)

def CRCoeffStatement : Prop :=
  CRPairSumStatement → ∀ (p : Parameters) (n m k : ℕ), k ≤ n+4*m →
    (∑ z ∈ crPairs (k+2), |crCoeff p k z|) ≤ crM p n m / 8

def CRScoreRepStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), GeometryStatement →
    ∀ (n m k R : ℕ) (B : Finset (Torus d L)) (b s : Torus d L),
    CRMove B R b s → k ≤ n+4*m →
    crRep (k+2) 2 (R+1) (crM p n m) (fun σ => p.t * score k b s σ)

def CRScoreBuildStatement : Prop :=
  CRRepLinearStatement → CRRepSumStatement → CRRepMulStatement →
  CRPhiStatement → CRRowStatement → CRPairSumStatement →
  CRScoreIdentityStatement → CRCoeffStatement → CRScoreRepStatement

def CRJetRepStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), GeometryStatement →
    ∀ (n v R m : ℕ) (B : Finset (Torus d L)) (b s : Torus d L) (F : Test d L),
    CRMove B R b s → AdmissibleTest n v R F → ∀ j ≤ 2*m,
    crRep (n+2*j) (v+2*j) (R+1) (crM p n m ^ j) (crJet p n b s F j)

def CRJetBuildStatement : Prop :=
  CRRepMulStatement → CRRepPadStatement → CRScoreRepStatement → CRJetRepStatement

structure CRWords : Prop where
  first : CRRepFirstStatement
  pad : CRRepPadStatement
  mul : CRRepMulStatement
  normalize : CRRepUnitStatement
  phi : CRPhiStatement
  rowRep : CRRowStatement
  pairs : CRPairSumStatement
  scoreId : CRScoreIdentityStatement
  coeff : CRCoeffStatement
  jets : CRJetRepStatement

def CRWordsStatement : Prop := CRWords

end Parisi
