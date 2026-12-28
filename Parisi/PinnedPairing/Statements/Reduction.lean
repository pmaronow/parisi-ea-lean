module
public import Parisi.PinnedPairing.Statements.Fields

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def ppPresentation (p : Parameters) (i : System) (B : Finset (Torus d L))
    (m n v R j : ℕ) (U : Test d L) : Prop :=
  j ≤ 4*m ∧ ∀ k : ℕ, ∃ (N : Node d L) (S : Shift d L) (r : Torus d L),
    radius r ≤ 4*R+3 ∧ N.OK r (n+k) (v+B.card) (4*R+3) ∧ len N.chain = j ∧
    S.OK r n (4*R+3) ∧ |ppTerm p i B n U k| ≤ 2 * |N.eval p i S.field|

def ppTrial (p : Parameters) (i : System) (B : Finset (Torus d L))
    (m n v R j : ℕ) (U : Test d L) : Prop :=
  First n U ∧ expect p i ∅ (fun σ => |U σ|) ≤ 2 ∧ ppPresentation p i B m n v R j U

def ppNodeSlotsStatement : Prop :=
  ∀ {d : Dim} {L : Side} (N : Node d L) (S : Shift d L) (r : Torus d L)
    (n k v R : ℕ), ppGeometry d L → SpectrumFacts d L → chainFacts d L →
    N.OK r (n+k) v R → S.OK r n R →
    FieldFirst (n+k) (fun σ x => S.field σ x * applyChain N.chain N.input.value σ x)

def ppProjectOriginStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Form d L) (e : Emission d L) (r : Torus d L) (m n v R k : ℕ),
    auxFacts p d L → ppGeometry d L → ppGood p i d L → SpectrumFacts d L →
    chainFacts d L → highFacts p i d L → F.Small n R → e.OK r m n v R →
    ppTerm p i B n (ppOrd F e) k =
      expect p i ∅ (fun σ => ppOdd r (ppMasked B n k F) σ 0 *
        applyChain e.chain e.shift.field σ 0)

def ppOrdinaryReductionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Form d L) (e : Emission d L) (r : Torus d L) (m n v R : ℕ),
    auxFacts p d L → ppGeometry d L → ppGood p i d L → SpectrumFacts d L →
    chainFacts d L → highFacts p i d L → nearPins B →
    F.Small n R → e.OK r m n v R → F.width + chainWidth e.chain ≤ v →
    ppPresentation p i B m n v R (len e.chain) (ppOrd F e)

def ppCrossReductionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (B : Finset (Torus d L))
    (m v R : ℕ), auxFacts p d L → ppGeometry d L → ppGood p i d L → SpectrumFacts d L →
    chainFacts d L → nearPins B → symmetricPins B → 4 ≤ m → 1 ≤ v →
    ppPresentation p i B m 2 v R 1 (ppCross d L)

def ppTrialsStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (B : Finset (Torus d L))
    (m n v R : ℕ), auxFacts p d L → ppGeometry d L → ppGood p i d L → SpectrumFacts d L →
    chainFacts d L → highFacts p i d L → nearPins B → 4 ≤ m → 1 ≤ v →
    (∀ (F : Form d L) (e : Emission d L) (r : Torus d L),
      F.Small n R → e.OK r m n v R → F.width + chainWidth e.chain ≤ v →
      ppTrial p i B m n v R (len e.chain) (ppOrd F e)) ∧
    (symmetricPins B → ppTrial p i B m 2 v R 1 (ppCross d L))

end Parisi
