module
public import Parisi.OddIteration.Statements.Control

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

abbrev OiPair := System → ℝ
abbrev OiCert := ℝ → OiPair → Prop

def oiStable (P : OiCert) : Prop :=
  P 0 (fun _ => 0) ∧
  (∀ (a b : ℝ) (z : OiPair), 0 ≤ a → a ≤ b → P a z → P b z) ∧
  ∀ (a b s : ℝ) (z y : OiPair), 0 ≤ a → 0 ≤ b → P a z → P b y →
    P (|s| * a+b) (fun i => s*z i+y i)

variable {d : Dim} {L : Side}

def oiCharged (j : ℕ) (l : List (ℝ × Node d L)) : ℝ :=
  mass (l.filter fun a => decide (len a.2.chain = j+1)) +
    (d.val:ℝ) * mass (l.filter fun a => decide (len a.2.chain < j))

def oiValue (Z : Node d L → OiPair) (h : ℕ) (N : Node d L) : OiPair :=
  fun i => oiDiscount d h * Z N i

def oiSum (Z : Node d L → OiPair) (h : ℕ) (l : List (ℝ × Node d L)) : OiPair :=
  fun i => oiDiscount d h * evalList l (fun M => Z M i)

def oiResidual (Z : Node d L → OiPair) (h : ℕ) (N : Node d L)
    (l : List (ℝ × Node d L)) : OiPair :=
  fun i => oiValue Z h N i - oiSum Z h l i

def oiFoldStatement : Prop :=
  ∀ (d : Dim) (L : Side) (P : OiCert) (Z : Node d L → OiPair) (h j : ℕ)
    (l : List (ℝ × Node d L)) (u : ℝ), oiStable P → 0 ≤ u →
    (∀ a ∈ l, (len a.2.chain = j+1 ∨ len a.2.chain < j) ∧
      P u (oiValue Z (oiInc h j (len a.2.chain)) a.2)) →
    0 ≤ oiCharged j l ∧ P (oiCharged j l * u) (oiSum Z h l)

def oiJoinStatement : Prop :=
  ∀ (P : OiCert) (z y : OiPair) (H a : ℝ) (s : ℕ), oiStable P → 1 ≤ H →
    0 ≤ a → a ≤ H → P H (fun i => z i - y i) → P (a * (2*H)^s) y →
    P ((2*H)^(s+1)) z

def oiRules (m k : ℕ) (H : ℝ) (P : OiCert) (Z : Node d L → OiPair)
    (I : ℕ → Node d L → Prop) : Prop :=
  ∀ (t h : ℕ) (N : Node d L), oiState m k t h (len N.chain) → I t N →
    ((h = 2*m ∨ len N.chain = 4*m) → P 1 (oiValue Z h N)) ∧
    (h < 2*m → len N.chain < 4*m → t < 10*m^2 →
      ∃ l : List (ℝ × Node d L), oiCharged (len N.chain) l ≤ H ∧
        (∀ a ∈ l, (len a.2.chain = len N.chain+1 ∨ len a.2.chain < len N.chain) ∧
          I (t+1) a.2) ∧ P H (oiResidual Z h N l))

def oiSubtreeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m k : ℕ) (H : ℝ) (P : OiCert) (Z : Node d L → OiPair)
    (I : ℕ → Node d L → Prop), 4 ≤ m → k ≤ 4*m → 1 ≤ H → oiStable P →
    oiRules m k H P Z I →
    ∀ (t h : ℕ) (N : Node d L), oiState m k t h (len N.chain) → I t N →
      P ((2*H)^(10*m^2-t)) (oiValue Z h N)

def oiTreeInductionStatement : Prop :=
  oiRankStatement → oiFoldStatement → oiJoinStatement → oiSubtreeStatement

def oiTreeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (N : Node d L) (H : ℝ) (P : OiCert)
    (Z : Node d L → OiPair) (I : ℕ → Node d L → Prop), 4 ≤ m → len N.chain ≤ 4*m →
    1 ≤ H → oiStable P → oiRules m (len N.chain) H P Z I → I 0 N →
    P ((2*H)^(10*m^2)) (Z N)

end Parisi
