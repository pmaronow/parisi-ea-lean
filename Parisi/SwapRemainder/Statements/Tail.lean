module
public import Parisi.SwapRemainder.Statements.Signed
public import Parisi.SwapRemainder.Statements.Split

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

def SRPullbackStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (x s : Torus d L) (P Q : Test d L → ℝ),
    (∀ F, First n F → Q F = P (swapTest x (x+s) F)) →
    ∀ U W : Test d L, First n U → First n W →
      let V := swapTest x (x+s) W
      First n (fun σ => U σ ^ 2) ∧ First n (fun σ => V σ ^ 2) ∧
      First n (fun σ => |U σ - V σ|) ∧
      Q (fun σ => V σ ^ 2) = P (fun σ => W σ ^ 2) ∧
      Q (fun σ => |U σ - V σ|) = P (fun σ => |swapTest x (x+s) U σ - W σ|)

def SRSiteStatement : Prop :=
  ∀ (p : Parameters) (D C : ℝ) (d : Dim) (L : Side) (i : System),
    0 < C → scoreFacts p D d L → sRPathLaw p d L i → sRSigned p C d L i →
    ∀ (m n : ℕ) (x s : Torus d L), 4 ≤ m → 1 ≤ n → s ≠ 0 →
    ∀ U W : Test d L, First n U → First n W →
      |taylorTail p i m x s U| ≤ wordCost C n m *
        ((1 + (radius s:ℝ))^m * hMoment p d L i m *
          (Real.sqrt (expect p i ∅ (fun σ => U σ ^ 2)) +
            Real.sqrt (expect p i ∅ (fun σ => W σ ^ 2))) +
          expect p i ∅ (fun σ => |swapTest x (x+s) U σ - W σ|))

def SRTailStatement : Prop :=
  ∀ (p : Parameters) (D C : ℝ) (d : Dim) (L : Side) (i : System),
    0 < C → scoreFacts p D d L → sRPathLaw p d L i → sRSigned p C d L i →
    tailFacts p C d L i

def SRTailRaiseStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (i : System),
    tailFacts p C d L i → tailFacts p (6*C) d L i

end Parisi
