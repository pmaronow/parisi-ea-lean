module
public import Parisi.OddIteration.Statements.Tree

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

def oiX (C : ℝ) (m n v b : ℕ) : ℝ := (C+1)*((n:ℝ)+v+b+100*(m:ℝ)^3)
def oiH (C : ℝ) (m n v b : ℕ) : ℝ := 8 * oiX C m n v b ^ (4*m+2)
def oiG (C : ℝ) (m n v b : ℕ) : ℝ := (2 * oiH C m n v b)^(10*m^2)
def oiJ (C : ℝ) (m n v R : ℕ) : ℝ :=
  oiH C m n v 0 * (1 + 3*(growRadius 60 m R : ℝ))^m

def oiFreeExp (C : ℝ) := 100*(C+110)
def oiPinExp (C : ℝ) (A : ℕ) := 60*(C+110)*(9+3*(A:ℝ))*A
def oiOut (C D P : ℝ) (A : ℕ) := oiPinExp C A + (D+P)

def oiBaseCostStatement : Prop :=
  ∀ (C : ℝ) (m n v b a u : ℕ), 0 < C → 4 ≤ m →
    a ≤ enlarge 60 m n → u ≤ enlarge 60 m v →
    let X := oiX C m n v b
    2 ≤ X ∧ (u:ℝ)+b ≤ X ∧ C * ((a+m : ℕ) : ℝ) ≤ X

def oiLocalCostStatement : Prop :=
  ∀ (C : ℝ) (m n v b : ℕ), 0 < C → 4 ≤ m →
    let H := oiH C m n v b
    1 ≤ H ∧ ∀ a u : ℕ, a ≤ enlarge 60 m n → u ≤ enlarge 60 m v →
      (u:ℝ) * wordCost C a m + u * shortSize m u ≤ H ∧
      (u:ℝ) * wordCost C a m ≤ H ∧ ((u:ℝ)+b)^2 * wordCost C a m ≤ H

def oiPowerCostStatement : Prop := oiBaseCostStatement → oiLocalCostStatement

def oiBranchStatement : Prop :=
  ∀ (d : Dim) (L : Side) (C H : ℝ) (E : Expansion d L) (N : Node d L)
    (r : Torus d L) (m n v R : ℕ), outcome C E N r m n v R →
    (v:ℝ) * wordCost C n m + v * shortSize m v ≤ H → oiCharged (len N.chain) E.children ≤ H

def oiStepCostStatement : Prop :=
  oiLocalCostStatement → ∀ (C : ℝ) (m n v R : ℕ), 0 < C → 4 ≤ m →
    1 ≤ oiJ C m n v R ∧ ∀ a u S : ℕ, a ≤ enlarge 60 m n → u ≤ enlarge 60 m v →
      S ≤ growRadius 60 m R →
      (u:ℝ)^2 * wordCost C a m * (1+3*(S:ℝ))^m ≤ oiJ C m n v R

def oiLogXStatement : Prop :=
  ∀ (C : ℝ) (m n v b : ℕ), 0 < C → 4 ≤ m → 1 ≤ n → 1 ≤ v →
    Real.log (oiX C m n v b) ≤ (C+110)*((m:ℝ)+Real.log ((n:ℝ)+v+b))

def oiLogHStatement : Prop :=
  ∀ (C : ℝ) (m n v b : ℕ), 0 < C → 4 ≤ m → 1 ≤ n → 1 ≤ v →
    Real.log (2 * oiH C m n v b) ≤
      6*(C+110)*m*((m:ℝ)+Real.log ((n:ℝ)+v+b))

def oiLogHBoundStatement : Prop := oiLogXStatement → oiLogHStatement

def oiLogGStatement : Prop :=
  ∀ (C : ℝ) (m n v b : ℕ), 0 < C → 4 ≤ m → 1 ≤ n → 1 ≤ v →
    Real.log (oiG C m n v b) ≤
      60*(C+110)*((m:ℝ)^4 + (m:ℝ)^3 * Real.log ((n:ℝ)+v+b))

def oiLogGBoundStatement : Prop := oiLogHStatement → oiLogGStatement

def oiLogRadiusStatement : Prop :=
  ∀ m R : ℕ, Real.log (1+3*(growRadius 60 m R:ℝ)) ≤
    13+60*(m:ℝ)^2+Real.log (1+(R:ℝ))

def oiLogJStatement : Prop :=
  ∀ (C : ℝ) (m n v R : ℕ), 0 < C → 4 ≤ m → 1 ≤ n → 1 ≤ v →
    Real.log (oiJ C m n v R) ≤
      6*(C+110)*m*((m:ℝ)+Real.log ((n:ℝ)+v)) +
        m*(13+60*(m:ℝ)^2+Real.log (1+(R:ℝ)))

def oiLogJBoundStatement : Prop := oiLogHStatement → oiLogRadiusStatement → oiLogJStatement

def oiFreeCostStatement : Prop :=
  ∀ (C : ℝ) (m n v R : ℕ), 0 < C → 4 ≤ m → 1 ≤ n → 1 ≤ v →
    oiG C m n v 0 * oiJ C m n v R ≤ Real.rpow (Xi m n v R) (oiFreeExp C)

def oiXiBoundStatement : Prop := oiLogGStatement → oiLogJStatement → oiFreeCostStatement

def oiLogPinStatement : Prop :=
  ∀ (d : Dim) (A m b n v R : ℕ), extended d A m b n v R →
    (m:ℝ)^4 + (m:ℝ)^3 * Real.log ((n:ℝ)+v+b) ≤
      (9+3*(A:ℝ))*A*Real.log d.val / m

def oiPinCostStatement : Prop :=
  ∀ (d : Dim) (C : ℝ) (A m b n v R : ℕ), 0 < C → extended d A m b n v R →
    oiG C m n v b ≤ budget d (oiPinExp C A) m

def oiPinBoundStatement : Prop := oiLogGStatement → oiLogPinStatement → oiPinCostStatement

def oiBudgetStatement : Prop :=
  ∀ (d : Dim) (C D P : ℝ) (A m : ℕ), 0 < C → 0 < D → 0 < P → 1 ≤ A → 4 ≤ m →
    1 ≤ budget d (D+P) m ∧ budget d D m ≤ budget d (D+P) m ∧
    budget d P m ≤ budget d (D+P) m ∧
    budget d (oiPinExp C A) m * budget d (D+P) m = budget d (oiOut C D P A) m

def oiCostsStatement : Prop :=
  oiLocalCostStatement ∧ oiBranchStatement ∧
  (∀ (C : ℝ) (m n v R : ℕ), 0 < C → 4 ≤ m →
    1 ≤ oiJ C m n v R ∧ ∀ a u S : ℕ, a ≤ enlarge 60 m n → u ≤ enlarge 60 m v →
      S ≤ growRadius 60 m R →
      (u:ℝ)^2 * wordCost C a m * (1+3*(S:ℝ))^m ≤ oiJ C m n v R) ∧
  oiFreeCostStatement ∧ oiPinCostStatement ∧ oiBudgetStatement

end Parisi
