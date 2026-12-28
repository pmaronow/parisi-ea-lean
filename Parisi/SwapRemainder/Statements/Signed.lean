module
public import Parisi.SwapRemainder.Statements.Law
public import Parisi.SwapRemainder.Statements.Taylor

@[expose] public section
noncomputable section
open Set
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def sRMass (n : ℕ) (E : Test d L → ℝ) (z : SRTuple d L n) : ℝ := E (sRAtom z)

def sREval (n : ℕ) (E : Test d L → ℝ) : Prop :=
  ∀ U : Test d L, First n U → E U = ∑ z, sRMass n E z * U (sRFill z)

def SRAtomsStatement : Prop :=
  SRFiberStatement → ∀ (d : Dim) (L : Side) (n : ℕ) (E : Test d L → ℝ),
    sRFinite E → (∀ z, 0 ≤ sRMass n E z) ∧ sREval n E

def SRPointStatement : Prop :=
  ∀ (C u v : ℝ) (n m : ℕ) (f : ℕ → ℝ), 1 ≤ C → 0 ≤ u → 0 ≤ v → 1 ≤ n → 4 ≤ m →
    (∀ j < 2*m, |f j| ≤ wordCost C n m * u) →
    |v - (∑ j ∈ Finset.range (2*m), f j / j.factorial)| ≤ wordCost (2*C) n m * (u+v)

def SRSignsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (E : Test d L → ℝ), sREval n E →
    ∃ U : Test d L, First n U ∧ UnitTest U ∧ E U = ∑ z, |sRMass n E z|

def SRMomentCostStatement : Prop :=
  ∀ (n m : ℕ) (C r h M : ℝ), 1 ≤ C → 0 ≤ r → 0 ≤ h →
    Real.sqrt M ≤ (2 * (1+r))^m * h →
    wordCost C n m * M ≤ wordCost (2*C) n m * ((1+r)^m * h)^2

def SRHeightStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ),
    0 ≤ hMoment p d L i m

def SRRepresentStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (i : System),
    sRPathLaw p d L i → sRJets p C d L i →
    ∀ (m n : ℕ) (x s : Torus d L), 1 ≤ n → s ≠ 0 → sREval n (taylorTail p i m x s)

def sRSigned (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (i : System) : Prop :=
  ∀ (m n : ℕ) (x s : Torus d L), 4 ≤ m → 1 ≤ n → s ≠ 0 →
    let E := taylorTail p i m x s
    let P := expect (d := d) (L := L) p i ∅
    let Q := fun U => along p i ∅ x s U 1
    sREval n E ∧
    (∀ z, |sRMass n E z| ≤ wordCost C n m * (sRMass n P z + sRMass n Q z)) ∧
    (∑ z, |sRMass n E z|) ≤ wordCost C n m *
      ((1 + (radius s:ℝ))^m * hMoment p d L i m)^2

def SRSignedStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (i : System), 1 ≤ C →
    sRPathLaw p d L i → sRJets p C d L i →
    highFacts p i d L → sRSigned p (2*C) d L i

def SRLinearStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (i : System),
    sRSigned p C d L i → sRLinear p d L i

end Parisi
