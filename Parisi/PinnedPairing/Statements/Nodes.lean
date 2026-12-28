module
public import Parisi.Spatial.Iteration
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def ppGeometry (d : Dim) (L : Side) : Prop :=
  (unit d L ≠ 0 ∧ radius (unit d L) = 1) ∧
  (∀ x y : Torus d L, radius (x+y) ≤ radius x + radius y) ∧
  (∀ x y : Torus d L, radius (x-y) ≤ radius x + radius y) ∧
  (∀ a x y : Torus d L, torusDist (a+x) (a+y) = torusDist x y) ∧
  (∀ a x y : Torus d L, torusDist (a-x) (a-y) = torusDist x y)

def ppAxis (d : Dim) (L : Side) : Shift d L := ⟨0, unit d L, 0, 1⟩

def ppMask (B : Finset (Torus d L)) (n k : ℕ) : Form d L :=
  ⟨B.card, [⟨1, B, hits n k B⟩]⟩

def ppMixedWord (B : Finset (Torus d L)) (k : ℕ) : Chain d L :=
  [.mult (ppMask B 2 k), .conv 0]

def ppMasked (B : Finset (Torus d L)) (n k : ℕ) (F : Form d L) : Field d L :=
  fun σ x => hits n k B (move σ x) * F.value σ x

def ppOdd (r : Torus d L) (Y : Field d L) : Field d L :=
  fun σ x => (Y σ x - Y (flipped σ (x+x+r)) x) / 2

def ppHalf (d : Dim) (L : Side) : Field d L :=
  fun σ x => phiDiff (unit d L) 0 1 σ x / 2

def ppGeometryStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side), ppGeometry d L

def ppHitsStatement : Prop :=
  ∀ {d : Dim} {L : Side} (B : Finset (Torus d L)) (n k : ℕ),
    UnitTest (hits n k B) ∧ AtSites (n+k) B (hits n k B) ∧
    (∀ σ, 0 ≤ hits n k B σ) ∧
    ∀ σ x, (ppMask B n k).value σ x = hits n k B (move σ x)

def ppAttachStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F : Form d L) (B : Finset (Torus d L)) (n k R : ℕ),
    F.Small n R → nearPins B → UnitTest (hits n k B) → AtSites (n+k) B (hits n k B) →
    ∃ G : Form d L, G.Small (n+k) (R+3) ∧ G.width ≤ F.width + B.card ∧
      G.value = ppMasked B n k F

def ppOddFormStatement : Prop :=
  ∀ {d : Dim} {L : Side} (G : Form d L) (r : Torus d L) (n R : ℕ),
    ppGeometry d L → G.Small n R →
    ∃ H : Form d L, H.Small n (radius r + R) ∧ H.width ≤ G.width ∧
      H.value = ppOdd r G.value ∧ IsOdd r H.value

def ppReverseStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (r : Torus d L) (n k R : ℕ),
    chainOK J r n R →
    chainOK J.reverse r (n+k) (4*R+3) ∧ len J.reverse = len J ∧
      chainWidth J.reverse = chainWidth J

def ppEvenMaskStatement : Prop :=
  ∀ {d : Dim} {L : Side} (B : Finset (Torus d L)) (k : ℕ),
    nearPins B → symmetricPins B → UnitTest (hits 2 k B) → AtSites (2+k) B (hits 2 k B) →
    (ppMask B 2 k).Small (2+k) 3 ∧ IsEven (unit d L) (ppMask B 2 k).value

def ppHalfStatement : Prop :=
  ∀ (d : Dim) (L : Side), ppGeometry d L →
    (ppAxis d L).OK (unit d L) 2 3 ∧
    ∃ G : Form d L, G.Small 2 3 ∧ G.width = 1 ∧
      G.value = ppHalf d L ∧ IsOdd (unit d L) G.value

def ppOrdinaryNodeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (B : Finset (Torus d L)) (m n v R k : ℕ)
    (F : Form d L) (e : Emission d L) (r : Torus d L),
    ppGeometry d L → nearPins B → F.Small n R → e.OK r m n v R →
    F.width + chainWidth e.chain ≤ v →
    radius r ≤ 4*R+3 ∧ ∃ N : Node d L,
      N.OK r (n+k) (v+B.card) (4*R+3) ∧ N.chain = e.chain.reverse ∧
      len N.chain = len e.chain ∧ N.input.value = ppOdd r (ppMasked B n k F)

def ppCrossNodeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (B : Finset (Torus d L)) (v R k : ℕ),
    ppGeometry d L → nearPins B → symmetricPins B → 1 ≤ v →
    (ppAxis d L).OK (unit d L) 2 (4*R+3) ∧ radius (unit d L) ≤ 4*R+3 ∧
    ∃ N : Node d L, N.OK (unit d L) (2+k) (v+B.card) (4*R+3) ∧
      N.chain = ppMixedWord B k ∧ len N.chain = 1 ∧ N.input.value = ppHalf d L

end Parisi
