module
public import Parisi.LocalChain.Statements.Algebra

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

section
variable {d : Dim} {L : Side}

def lcSite (a b : ℕ) (z : Torus d L) : Form d L :=
  ⟨1, [⟨1, {z}, fun σ => u σ a b z⟩]⟩

def lcRowCoeff (s : Torus d L) : Vec d L :=
  fun z => torusK d L 0 z - torusK d L s z +
    torusK d L 0 s * (identity d L 0 z - identity d L s z)

def lcRowForm (s : Torus d L) (a b : ℕ) : Form d L :=
  lcWeighted 1 (lcRowCoeff s) (lcSite a b)

def lcPhiForm (s : Torus d L) (a b : ℕ) : Form d L :=
  lcAdd (lcSite a b (0 : Torus d L)) (lcScale (-1) (lcSite a b s))

def LCSingle (s : Torus d L) (n R : ℕ) (F : Form d L) (H : Field d L) : Prop :=
  F.Valid n R ∧ F.width = 1 ∧ F.mass ≤ 2 ∧ F.value = H ∧ IsOdd s F.value

end

def LCSiteStatement : Prop :=
  ∀ {d : Dim} {L : Side} (a b n R : ℕ) (z : Torus d L),
    (a < n → b < n → radius z ≤ R → (lcSite a b z).Valid n R) ∧
    (lcSite a b z).mass = 1 ∧ ∀ σ x, (lcSite a b z).value σ x = u σ a b (x+z)

def LCPhiStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L) (a b n : ℕ), a < n → b < n →
    LCSingle s n (radius s) (lcPhiForm s a b) (phiDiff s a b)

def LCPhiStepStatement : Prop :=
  LCSiteStatement → LCFormAddStatement → LCFormScaleStatement → GeometryStatement → LCPhiStatement

def LCRowCancelStatement : Prop :=
  LCKernelStatement →
  ∀ {d : Dim} {L : Side} (s : Torus d L),
    lcRowCoeff s 0 = 0 ∧ lcRowCoeff s s = 0 ∧
      ∀ z, |lcRowCoeff s z| ≤ torusK d L 0 z + torusK d L s z

def LCRowBudgetStatement : Prop :=
  LCRowCancelStatement → LCKernelStatement → GeometryStatement → TorusProfileStatement →
  ∀ {d : Dim} {L : Side} (s : Torus d L),
    (∑ z, |lcRowCoeff s z|) ≤ 2 ∧
      ∀ z, lcRowCoeff s z ≠ 0 → radius z ≤ radius s + 1

def LCRowSignStatement : Prop :=
  LCKernelStatement →
  ∀ {d : Dim} {L : Side} (s z : Torus d L), lcRowCoeff s (s-z) = -lcRowCoeff s z

def LCRowTransportStatement : Prop :=
  LCKernelStatement →
  ∀ {d : Dim} {L : Side} (s : Torus d L) (a b : ℕ) (σ : Config d L) (x : Torus d L),
    (∑ z, lcRowCoeff s z * u σ a b (x+z)) = row s a b σ x

def LCRowValueStatement : Prop :=
  LCSiteStatement → LCFormWeightedSumsStatement → LCKernelStatement →
    LCRowTransportStatement → LCRowSignStatement →
  ∀ {d : Dim} {L : Side} (s : Torus d L) (a b : ℕ),
    (lcRowForm s a b).value = row s a b ∧ IsOdd s (lcRowForm s a b).value

def LCRowFormBudgetStatement : Prop :=
  LCSiteStatement → LCFormWeightedSitesStatement → LCFormWeightedSumsStatement →
  ∀ {d : Dim} {L : Side} (s : Torus d L) (a b n : ℕ), a < n → b < n →
    (∑ z, |lcRowCoeff s z|) ≤ 2 → (∀ z, lcRowCoeff s z ≠ 0 → radius z ≤ radius s + 1) →
    (lcRowForm s a b).Valid n (radius s + 1) ∧ (lcRowForm s a b).mass ≤ 2

def LCRowsStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L) (a b n : ℕ), a < n → b < n →
    LCSingle s n (radius s) (lcPhiForm s a b) (phiDiff s a b) ∧
    LCSingle s n (radius s + 1) (lcRowForm s a b) (row s a b)

def LCRowsLeavesStatement : Prop :=
  LCSiteStatement ∧ LCPhiStepStatement ∧ LCRowCancelStatement ∧ LCRowBudgetStatement ∧
  LCRowSignStatement ∧ LCRowTransportStatement ∧ LCRowValueStatement ∧ LCRowFormBudgetStatement

end Parisi
