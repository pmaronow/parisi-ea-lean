module
public import Parisi.ComparisonRecursion.Statements.Words
public import Parisi.ComparisonRecursion.Statements.Positive

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

structure CRCase (p : Parameters) (B : Finset (Torus d L)) (c A : ℕ) (K : ℝ)
    (m n v R : ℕ) : Prop where
  data : CRData p d L c A K
  near : nearPins B
  ext : extended d A m B.card n v R
  num : CRNumbers p d K m n v R
  enlarged : extended d (A+1) m B.card (n+4*m) (v+6*m+1) (R+1)
  fit : crCharge p B c K (eta d) m (n+4*m) (v+6*m+1) (R+1) ≤
    crCharge p B (c+1) K 1 m n v R

def CRCaseStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRData p d L c A K →
    nearPins B → extended d A m B.card n v R → CRCase p B c A K m n v R

def crShift (b s : Torus d L) (a a' : ℕ) : Shift d L := ⟨b,s,a,a'⟩

def crNode (s : Torus d L) (ψ : Form d L) : Node d L := ⟨[.conv s], ψ⟩

def CRTranslationStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (s x y z : Torus d L),
    convolve s false (x+z) (y+z) = convolve s false x y

def CRConvStatement : Prop :=
  CRTranslationStatement → GeometryStatement →
    ∀ (d : Dim) (L : Side) (s b : Torus d L) (a a' : ℕ) (ψ : Form d L),
    (∀ σ x, ψ.value σ x = phiDiff s a a' σ (x+b) / 2) →
    ∀ σ, act (convolve s) (phiDiff s a a' σ) b =
      2 * applyChain [.conv s] ψ.value σ 0

def CRSplitStatement : Prop :=
  CRConvStatement → CRTranslationStatement → CRRepFirstStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side) (c A : ℕ) (K : ℝ), CRData p d L c A K →
    ∀ (B : Finset (Torus d L)) (b s : Torus d L) (a a' k R : ℕ) (F ψ : Form d L),
      a < k → a' < k → F.Small k R → ψ.Small k R →
      (∀ σ x, ψ.value σ x = phiDiff s a a' σ (x+b) / 2) →
      ∀ i, expect p i B (fun σ => F.value σ 0 * row s a a' σ b) =
        pinnedPair p i B F [] (crShift b s a a').field + 2 * (crNode s ψ).pin p i B F

def CRInputsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (b s : Torus d L)
    (A m n v R a a' : ℕ) (F ψ : Form d L), nearPins B → extended d A m B.card n (v+1) (R+1) →
    CRMove B R b s → a < n → a' < n → a ≠ a' →
    F.Small n (R+1) → F.width ≤ v → ψ.Small n (R+1) → ψ.width = 1 →
    IsOdd (b+b+s) ψ.value →
      (Emission.mk [] (crShift b s a a')).OK (b+b+s) m n (v+1) (R+1) ∧
      F.width + chainWidth ([] : Chain d L) ≤ v+1 ∧
      pinInput B (crNode s ψ) F (b+b+s) A m n (v+1) (R+1)

def CRMixStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    ∀ (J X Y : System → ℝ), (∀ i, J i = X i + 2 * Y i) →
    (∀ i, |X i| ≤ budget d K m * w d (len ([] : Chain d L)) * g p d L i + crH d K m) →
    |Y .original - Y .auxiliary| ≤ budget d K m ^ 3 *
      crCharge p B c K (eta d) m (n+4*m) (v+6*m+1) (R+1) →
    |J .original - J .auxiliary| ≤ budget d K m ^ 4 * crCharge p B (c+1) K 1 m n v R

def CRRetainStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    ∀ (b s : Torus d L) (a a' : ℕ) (G : Form d L), CRMove B R b s →
      a < n+4*m → a' < n+4*m → a ≠ a' →
      G.Small (n+4*m) (R+1) → G.width ≤ v+6*m →
      |crDiff p B (fun σ => G.value σ 0 * row s a a' σ b)| ≤
        budget d K m ^ 4 * crCharge p B (c+1) K 1 m n v R

def crTerm (p : Parameters) (n j : ℕ) (b s : Torus d L) (F : Test d L)
    (z : ℕ × ℕ) : Test d L := fun σ =>
  (crJet p n b s F j σ * phiDiff s z.2 z.1 σ b) * row s z.2 z.1 σ b

def CRNormalizeStatement : Prop :=
  CRWordsStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    ∀ (b s : Torus d L) (F : Test d L) (j : ℕ), CRMove B R b s →
    AdmissibleTest n v R F → j+1 ≤ 2*m → ∀ z ∈ crPairs (n+2*j+2),
      z.2 < n+4*m ∧ z.1 < n+4*m ∧ z.2 ≠ z.1 ∧
      ∃ G : Form d L, G.Small (n+4*m) (R+1) ∧ G.width ≤ v+6*m ∧
        ∀ σ, crJet p n b s F j σ * phiDiff s z.2 z.1 σ b =
          (2 * crM p n m ^ j) * G.value σ 0

def CRTermStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    ∀ (b s : Torus d L) (F : Test d L) (j : ℕ), CRMove B R b s →
    AdmissibleTest n v R F → j+1 ≤ 2*m → ∀ z ∈ crPairs (n+2*j+2),
      First (n+4*m) (crTerm p n j b s F z) ∧
      |crDiff p B (crTerm p n j b s F z)| ≤
        (2 * crM p n m ^ j) * (budget d K m ^ 4 * crCharge p B (c+1) K 1 m n v R)

def CRTermBuildStatement : Prop :=
  CRWordsStatement → CRNormalizeStatement → CRRetainStatement → CRTermStatement

def CRJetSumStatement : Prop :=
  CRWordsStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)), CRBase p d L →
    ∀ (b s : Torus d L) (n j k : ℕ) (F : Test d L),
    (∀ z ∈ crPairs (n+2*j+2), First k (crTerm p n j b s F z)) →
    crDiff p B (crJet p n b s F (j+1)) =
      ∑ z ∈ crPairs (n+2*j+2), crCoeff p (n+2*j) z * crDiff p B (crTerm p n j b s F z)

def CRJetCostStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    ∀ (j : ℕ) (f : ℕ × ℕ → ℝ), j+1 ≤ 2*m →
    let I := crPairs (n+2*j+2)
    let Q := crCharge p B (c+1) K 1 m n v R
    (∑ z ∈ I, |crCoeff p (n+2*j) z|) ≤ crM p n m / 8 →
    (∀ z ∈ I, |f z| ≤ (2 * crM p n m ^ j) * (budget d K m ^ 4 * Q)) →
      |∑ z ∈ I, crCoeff p (n+2*j) z * f z| ≤ budget d K m ^ 5 * Q

def CRJetZeroStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c A : ℕ) (K : ℝ) (m n v R : ℕ), CRCase p B c A K m n v R →
    ∀ (b s : Torus d L) (F : Test d L), CRMove B R b s → AdmissibleTest n v R F →
    ∀ j : ℕ, 1 ≤ j → j < 2*m →
    |crDiff p B (crJet p n b s F j)| ≤ budget d K m ^ 5 * crCharge p B (c+1) K 1 m n v R

end Parisi
