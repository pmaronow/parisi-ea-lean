module
public import Parisi.LocalChain.Statements.High
public import Parisi.LocalChain.Statements.Odd
public import Parisi.LocalChain.Statements.Offset
public import Parisi.LocalChain.Statements.Rows

@[expose] public section
namespace Parisi
open Spatial

def LCPositiveWidthObstructionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L),
    ¬ ∃ v : ℕ, 1 ≤ v ∧ v ≤ chainWidth [.conv s]

def LCColumnBoundsStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L → ∀ s x : Torus d L,
    (∑ y, |convolve s true y x|) ≤ 2 ∧
    sizeSq (fun y => convolve s true y x - convolve s false y x) ≤ (Real.sqrt (rho d L))^2

def LCHighFieldStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System), spectralFacts p d L i →
    ∀ (s : Torus d L) (a b : ℕ), a ≠ b →
      rms p i (highField s a b) ≤ Real.sqrt (lengthSq s) * Real.sqrt (g p d L i) ∧
      RowBound (lcHighMatrix s) (2 * Real.sqrt (rho d L))

def LCPackageLeavesStatement : Prop :=
  LCFormLeavesStatement ∧ LCNormLeavesStatement ∧ LCAlgebraLeavesStatement ∧
  LCRowsLeavesStatement ∧ LCOffsetLeavesStatement ∧ LCOddLeavesStatement ∧ LCHighLeavesStatement

def LCBlueprintStatement : Prop :=
  LCFormsStatement ∧ LCNormStatement ∧ LCAlgebraStatement ∧ LCRowsStatement ∧
  LCPositiveWidthObstructionStatement ∧ LCColumnBoundsStatement ∧ LCHighFieldStatement ∧
  LCOffsetOutputStatement ∧ LCOddStatement ∧ LCHighStatement

end Parisi
