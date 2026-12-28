module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

@[expose] public section
noncomputable section
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Parisi

def nrSqrtRegularStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I],
    let B := fun (A : Matrix I I ℝ) (i j : I) => CFC.sqrt A i j
    ContinuousOn B {A | A.PosSemidef} ∧ Measurable B

def nrSqrtRowsStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (A : Matrix I I ℝ), A.PosSemidef →
    ∀ i k, (∑ j, CFC.sqrt A i j * CFC.sqrt A k j) = A i k

def nrRectPSDStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (A : Matrix I I ℝ) (B : I → J → ℝ),
    (∀ i k, (∑ j, B i j * B k j) = A i k) → A.PosSemidef

def nrFactorStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I],
    ∃ B : Matrix I I ℝ → I → I → ℝ,
      ContinuousOn B {A | A.PosSemidef} ∧ Measurable B ∧
      ∀ A : Matrix I I ℝ, A.PosSemidef → ∀ i k, (∑ j, B A i j * B A k j) = A i k

end Parisi
