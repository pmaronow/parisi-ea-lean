module
public import Parisi.Spatial.Fields

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

namespace ColumnSwap
variable {d : Dim} {L : Side}

def turn (b s y : Torus d L) (σ : Config d L) : Config d L :=
  fun i => σ i ∘ Equiv.swap (y+b) (y+b+s)

def offsets (b s : Torus d L) (Z : Finset (Torus d L)) : Finset (Torus d L) :=
  (Z.image fun z => z-b) ∪ (Z.image fun z => z-s-b)

def charge (b s h : Torus d L) (a : Atom d L) : ℝ :=
  if h ∈ offsets b s a.offsets then 2 * |a.scalar| else 0

def envelope (C : Form d L) (b s h : Torus d L) : ℝ :=
  (C.atoms.map (charge b s h)).sum

def deltaMat (F : Field d L) (b s : Torus d L) (σ : Config d L) (H : Mat d L) :
    Mat d L := fun z y => (F σ z - F (turn b s y σ) z) * H z y

def sumsBound (M : Mat d L) (a : ℝ) : Prop :=
  (∀ z, ∑ y, |M z y| ≤ a) ∧ (∀ y, ∑ z, |M z y| ≤ a)

end ColumnSwap
open ColumnSwap

def csOffsetsStatement : Prop :=
  ∀ {d : Dim} {L : Side} (b s : Torus d L) (Z : Finset (Torus d L)),
    (offsets b s Z).card ≤ 2 * Z.card ∧
    ∀ h, h ∈ offsets b s Z ↔ h+b ∈ Z ∨ h+b+s ∈ Z

def csAtomChangeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n : ℕ) (a : Atom d L) (b s z y : Torus d L) (σ : Config d L),
    AtSites n a.offsets a.test → y-z+b ∉ a.offsets → y-z+b+s ∉ a.offsets →
    a.test (move σ z) = a.test (move (turn b s y σ) z)

def csEnvelopeSumStatement : Prop :=
  ∀ {d : Dim} {L : Side} (C : Form d L) (b s : Torus d L),
    C.mass ≤ 1 → (∀ a ∈ C.atoms, (offsets b s a.offsets).card ≤ 2 * C.width) →
    ∑ h, envelope C b s h ≤ 4 * (C.width : ℝ)

def csEnvelopePointStatement : Prop :=
  ∀ {d : Dim} {L : Side} (C : Form d L) (b s z y : Torus d L) (σ : Config d L),
    (∀ a ∈ C.atoms, UnitTest a.test ∧ (y-z ∉ offsets b s a.offsets →
      a.test (move σ z) = a.test (move (turn b s y σ) z))) →
    |C.value σ z - C.value (turn b s y σ) z| ≤ envelope C b s (y-z)

def csEnvelopeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R : ℕ) (C : Form d L) (b s : Torus d L),
    C.Small n R → (∑ h, envelope C b s h ≤ 4 * (C.width : ℝ)) ∧
      ∀ σ z y, |C.value σ z - C.value (turn b s y σ) z| ≤ envelope C b s (y-z)

def csReindexStatement : Prop :=
  ∀ {d : Dim} {L : Side} (M : Mat d L) (a : Vec d L) (t c : ℝ), 0 ≤ t →
    (∑ h, a h) ≤ c → (∀ z y, |M z y| ≤ a (y-z) * t) → sumsBound M (c*t)

def csSchurStatement : Prop :=
  ∀ {d : Dim} {L : Side} (M : Mat d L) (a : ℝ), 0 ≤ a → sumsBound M a → OpBound M a

def csActMulStatement : Prop :=
  ∀ {d : Dim} {L : Side} (P M : Mat d L) (v : Vec d L),
    act (mul P M) v = act P (act M v)

def csBilinearStatement : Prop :=
  ∀ {d : Dim} {L : Side} (M : Mat d L) (a : ℝ), OpBound M a →
    ∀ u v, |ip u (act M v)| ≤ a * Real.sqrt (sizeSq u) * Real.sqrt (sizeSq v)

def csDeltaStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R : ℕ) (C : Form d L) (b s : Torus d L) (σ : Config d L)
    (H : Mat d L) (t : ℝ), C.Small n R → 0 ≤ t → (∀ z y, |H z y| ≤ t) →
      sumsBound (deltaMat C.value b s σ H) (4 * C.width * t)

def csCutNormStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R : ℕ) (C : Form d L) (b s : Torus d L) (σ : Config d L)
    (P H : Mat d L) (t : ℝ), C.Small n R → OpBound P 1 → 0 ≤ t → (∀ z y, |H z y| ≤ t) →
    let M := mul P (deltaMat C.value b s σ H)
    let a : ℝ := 4 * C.width * t
    OpBound M a ∧ ∀ u v, |ip u (act M v)| ≤ a * Real.sqrt (sizeSq u) * Real.sqrt (sizeSq v)

end Parisi
