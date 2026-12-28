module
public import Parisi.OddIteration.Statements.Cost
public import Parisi.OddIteration.Statements.Envelope

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Filter

structure OiData (d : Dim) (L : Side) where
  p : Parameters
  C : ℝ
  r : Torus d L
  m : ℕ
  n : ℕ
  v : ℕ
  R : ℕ

variable {d : Dim} {L : Side}

def OiData.slots (x : OiData d L) (t : ℕ) := x.n+4*x.m*t
def OiData.sites (x : OiData d L) (t : ℕ) := x.v+6*x.m*t
def OiData.rad (x : OiData d L) (t : ℕ) := oiRadius x.m x.R t
def OiData.cost (x : OiData d L) (b : ℕ) := oiH x.C x.m x.n x.v b
def OiData.capN (x : OiData d L) := enlarge 60 x.m x.n
def OiData.capV (x : OiData d L) := enlarge 60 x.m x.v
def OiData.capR (x : OiData d L) := growRadius 60 x.m x.R

def oiSpace (x : OiData d L) (t : ℕ) : Prop :=
  x.R ≤ x.rad t ∧ x.slots t ≤ x.capN ∧ x.sites t ≤ x.capV ∧ x.rad t ≤ x.capR ∧
    smallSite d (x.sites t) (4*x.m)

def oiReady (x : OiData d L) : Prop :=
  0 < x.C ∧ momentRange d x.m ∧ 1 ≤ x.n ∧ 1 ≤ x.v ∧ radius x.r ≤ x.R ∧
  ∀ t, t ≤ 10*x.m^2 → oiSpace x t

def oiReg (x : OiData d L) (A b : ℕ) : Prop :=
  ∀ t, t ≤ 10*x.m^2 →
    extended d (A+100) x.m b (x.slots t) (x.sites t) (x.rad t)

def oiTrack (x : OiData d L) (t : ℕ) (N : Node d L) : Prop :=
  N.OK x.r (x.slots t) (x.sites t) (x.rad t) ∧ ends N.chain

def oiPTrack (x : OiData d L) (F : Form d L) (t : ℕ) (N : Node d L) : Prop :=
  oiTrack x t N ∧ F.Small (x.slots t) (x.rad t) ∧ F.width + N.width ≤ x.sites t ∧
    0 < len N.chain ∧ starts N.chain

def oiResult (x : OiData d L) (t : ℕ) (N : Node d L) (E : Expansion d L) : Prop :=
  outcome x.C E N x.r x.m (x.slots t) (x.sites t) (x.rad t)

def oiSupplyStatement : Prop :=
  (∀ᶠ d : Dim in atTop, ∀ (L : Side) (x : OiData d L), 0 < x.C → momentRange d x.m →
    1 ≤ x.n → 1 ≤ x.v → radius x.r ≤ x.R → (x.v:ℝ) ≤ Real.rpow d.val (1/8:ℝ) →
    oiReady x) ∧
  ∀ A : ℕ, 1 ≤ A → ∀ᶠ d : Dim in atTop, ∀ (L : Side) (x : OiData d L) (b : ℕ),
    0 < x.C → extended d A x.m b x.n x.v x.R → radius x.r ≤ x.R →
    oiReady x ∧ oiReg x A b

def oiEligibleStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : OiData d L) (t : ℕ) (N : Node d L),
    oiReady x → t ≤ 10*x.m^2 → oiTrack x t N → len N.chain < 4*x.m →
    stepOK N x.r x.m (x.slots t) (x.sites t) (x.rad t)

def oiChildrenStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : OiData d L) (t : ℕ) (N : Node d L)
    (E : Expansion d L) (u : ℕ), oiResult x t N E → u + N.width ≤ x.sites t →
    ∀ a ∈ E.children, (len a.2.chain = len N.chain+1 ∨ len a.2.chain < len N.chain) ∧
      oiTrack x (t+1) a.2 ∧ u + a.2.width ≤ x.sites (t+1)

def oiLeftNextStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : OiData d L) (t : ℕ) (F : Form d L),
    F.Small (x.slots t) (x.rad t) → F.Small (x.slots (t+1)) (x.rad (t+1))

def oiAdvanceStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : OiData d L) (t : ℕ) (N : Node d L)
    (E : Expansion d L) (b : ℕ), oiReady x → t ≤ 10*x.m^2 →
    oiTrack x t N → oiResult x t N E →
    oiCharged (len N.chain) E.children ≤ x.cost b ∧
    (∀ a ∈ E.children, (len a.2.chain = len N.chain+1 ∨ len a.2.chain < len N.chain) ∧
      oiTrack x (t+1) a.2) ∧
    ∀ F : Form d L, oiPTrack x F t N →
      (∀ a ∈ E.children, 0 < len a.2.chain ∧ starts a.2.chain) →
      ∀ a ∈ E.children, (len a.2.chain = len N.chain+1 ∨ len a.2.chain < len N.chain) ∧
        oiPTrack x F (t+1) a.2

def oiStageStatement : Prop := oiSupplyStatement ∧ oiEligibleStatement ∧ oiAdvanceStatement

end Parisi
