module
public import Parisi.Spatial.Iteration

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Filter

def oiRank (m h j : ℕ) := (2*m-h)*(4*m+1)+(4*m-j)

def oiState (m k t h j : ℕ) : Prop :=
  h ≤ 2*m ∧ j ≤ 4*m ∧ t + oiRank m h j ≤ 10*m^2 ∧ (0 < k → j = 0 → 0 < h)

def oiInc (h j l : ℕ) := if l < j then h+1 else h

def oiRankStatement : Prop :=
  ∀ m k : ℕ, 4 ≤ m → k ≤ 4*m →
    oiState m k 0 0 k ∧
    ∀ t h j : ℕ, oiState m k t h j → h < 2*m → j < 4*m →
      t < 10*m^2 ∧ ∀ l : ℕ, l = j+1 ∨ l < j →
        oiRank m (oiInc h j l) l < oiRank m h j ∧
        oiState m k (t+1) (oiInc h j l) l

def oiDiscount (d : Dim) (h : ℕ) : ℝ := (1 / (d.val:ℝ)) ^ h

def oiScalars (d : Dim) : Prop :=
  1 / (d.val:ℝ) ≤ Real.rpow d.val ((-1:ℝ)/2) ∧
  Real.rpow d.val ((-1:ℝ)/2) ≤ eta d ∧
  2 * eta d ≤ Real.rpow d.val ((-3:ℝ)/8) ∧ Real.rpow d.val ((-3:ℝ)/8) ≤ 1

def oiScalarsStatement : Prop := ∀ᶠ d : Dim in atTop, oiScalars d

def oiResetStatement : Prop :=
  ∀ d : Dim, oiScalars d → ∀ k h j : ℕ, (0 < k → j = 0 → 0 < h) →
    oiDiscount d h * w d j ≤ w d k ∧ oiDiscount d h * wRow d j ≤ wRow d k

def oiStopStatement : Prop :=
  ∀ d : Dim, oiScalars d → ∀ m h j : ℕ, 4 ≤ m → h = 2*m ∨ j = 4*m →
    oiDiscount d h * (2 * eta d)^j ≤ eta d * Real.rpow d.val (-(m:ℝ))

def oiControlStatement : Prop :=
  oiRankStatement ∧ oiResetStatement ∧ oiStopStatement ∧ oiScalarsStatement

end Parisi
