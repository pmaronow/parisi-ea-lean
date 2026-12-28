module
public import Parisi.OddExpansion.Statements.Blend
public import Parisi.OddExpansion.Statements.Errors

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def oeGrow (E : Expansion d L) (j : ℕ) : ℝ :=
  mass (E.children.filter (fun a => decide (len a.2.chain = j+1)))

def oeShort (E : Expansion d L) (j : ℕ) : ℝ :=
  mass (E.children.filter (fun a => decide (len a.2.chain < j)))

def oePack (C q : ℝ) (E : Expansion d L) (N : Node d L) (r : Torus d L)
    (m n v R : ℕ) : Prop :=
  oeGrow E (len N.chain) ≤ q * wordCost C n m ∧
  oeShort E (len N.chain) ≤ q * shortSize m v / d.val ∧
  ∀ a ∈ E.children, a.2.OK r (n+4*m) (N.width+6*m) (8*R+4*m+3) ∧
    ends a.2.chain ∧ (len a.2.chain = len N.chain+1 ∨ len a.2.chain < len N.chain)

def oeExtra (C q : ℝ) (E : Expansion d L) (N : Node d L) (r : Torus d L)
    (m n v R b : ℕ) : Prop :=
  (∀ a ∈ E.children, 0 < len a.2.chain ∧ starts a.2.chain) ∧
  (∀ a ∈ E.signals, a.2.OK r m (n+4*m) (N.width+6*m) (8*R+4*m+3) ∧
    0 < len a.2.chain ∧ radius a.2.shift.b ≤ 3*R ∧ radius a.2.shift.s ≤ 3*R) ∧
  mass E.signals ≤ q * wordCost C n m ∧
  E.correction.Valid (n+4*m) (8*R+4*m+3) ∧ E.correction.width ≤ v+6*m ∧
  E.correction.mass ≤ q * ((v:ℝ)+b) * wordCost C n m

def oeHalfMassStatement : Prop :=
  ∀ (d : Dim) (L : Side) (S T : Expansion d L) (M : Node d L) (r : Torus d L)
    (c : ℝ) (m n v R : ℕ), shortenOK S M r m n v R → taylorOK c T M r m n R →
    oeRules (1/2) (1/2) S T →
    oeGrow (oeBlend (1/2) (1/2) S T) (len M.chain) ≤ wordCost c n m ∧
    oeShort (oeBlend (1/2) (1/2) S T) (len M.chain) ≤ shortSize m v / d.val

def oeMergeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (S T : Expansion d L) (N M : Node d L) (r : Torus d L)
    (c : ℝ) (m n v R : ℕ), 0 < c → 4 ≤ m → 1 ≤ n →
    M.chain = N.chain → M.width ≤ N.width →
    shortenOK S M r m n v R → taylorOK c T M r m n R →
    oePack (oeCost c) 1 (oeBlend (1/2) (1/2) S T) N r m n v R

def oeHalfPinShapeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (S T : Expansion d L) (N M : Node d L) (r : Torus d L)
    (c : ℝ) (m n v R : ℕ), M.width ≤ N.width → 0 < len M.chain → starts M.chain →
    shortenOK S M r m n v R → taylorOK c T M r m n R →
    (∀ a ∈ S.children, 0 < len a.2.chain ∧ starts a.2.chain) →
    oeRules (1/2) (1/2) S T →
    let E := oeBlend (1/2) (1/2) S T
    (∀ a ∈ E.children, 0 < len a.2.chain ∧ starts a.2.chain) ∧
    (∀ a ∈ E.signals, a.2.OK r m (n+4*m) (N.width+6*m) (8*R+4*m+3) ∧
      0 < len a.2.chain ∧ radius a.2.shift.b ≤ 3*R ∧ radius a.2.shift.s ≤ 3*R)

def oeHalfPinMassStatement : Prop :=
  ∀ (d : Dim) (L : Side) (S T : Expansion d L) (m n v b : ℕ) (c C : ℝ),
    S.signals = [] → mass T.signals ≤ wordCost c n m →
    S.correction.mass ≤ shortSize m v → T.correction.mass ≤ b * wordCost c n m →
    wordCost c n m ≤ wordCost C n m → (2:ℝ)^(4*m+2) ≤ wordCost C n m →
    oeRules (1/2) (1/2) S T →
    let E := oeBlend (1/2) (1/2) S T
    mass E.signals ≤ wordCost C n m ∧ E.correction.mass ≤ ((v:ℝ)+b) * wordCost C n m

def oeMergePinStatement : Prop :=
  ∀ (d : Dim) (L : Side) (S T : Expansion d L) (N M : Node d L) (r : Torus d L)
    (c : ℝ) (m n v R b : ℕ), 0 < c → 4 ≤ m → 1 ≤ n →
    M.width ≤ N.width → 0 < len M.chain → starts M.chain →
    shortenOK S M r m n v R → taylorOK c T M r m n R →
    (∀ a ∈ S.children, 0 < len a.2.chain ∧ starts a.2.chain) →
    S.correction.Valid n (8*R+4*m) → S.correction.width ≤ v → S.correction.mass ≤ shortSize m v →
    T.correction.Valid (n+4*m) (8*R+4*m+3) → T.correction.width ≤ v+4*m →
    T.correction.mass ≤ b * wordCost c n m →
    oeExtra (oeCost c) 1 (oeBlend (1/2) (1/2) S T) N r m n v R b

def oeEmptyStatement : Prop :=
  ∀ (d : Dim) (L : Side) (C : ℝ) (N : Node d L) (r : Torus d L) (m n v R b : ℕ),
    oePack C 0 (oeZero d L) N r m n v R ∧ oeExtra C 0 (oeZero d L) N r m n v R b ∧
    (∀ (p : Parameters) (i : System) (F : Field d L), (oeZero d L).regular p i F = 0) ∧
    ∀ (p : Parameters) (i : System) (B : Finset (Torus d L)) (F : Form d L),
      (oeZero d L).pinnedAt p i B F = 0

def oeJoinPackStatement : Prop :=
  ∀ (d : Dim) (L : Side) (C a q : ℝ) (E G : Expansion d L) (N : Node d L)
    (r : Torus d L) (m n v R : ℕ), oeRules a 1 E G →
    oePack C 1 E N r m n v R → oePack C q G N r m n v R →
    oePack C (|a|+q) (oeBlend a 1 E G) N r m n v R

def oeJoinExtraStatement : Prop :=
  ∀ (d : Dim) (L : Side) (C a q : ℝ) (E G : Expansion d L) (N : Node d L)
    (r : Torus d L) (m n v R b : ℕ), oeRules a 1 E G →
    oeExtra C 1 E N r m n v R b → oeExtra C q G N r m n v R b →
    oeExtra C (|a|+q) (oeBlend a 1 E G) N r m n v R b

def oeOutcomeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (C q : ℝ) (E : Expansion d L) (N : Node d L)
    (r : Torus d L) (m n v R : ℕ), 0 < C → q ≤ v →
    oePack C q E N r m n v R → outcome C E N r m n v R

def oeEndMassStatement : Prop :=
  ∀ (d : Dim) (L : Side) (C q : ℝ) (E : Expansion d L) (N : Node d L)
    (r : Torus d L) (m n v R b : ℕ), 0 < C → q ≤ v →
    oeExtra C q E N r m n v R b →
    mass E.signals ≤ v * wordCost C n m ∧
      E.correction.mass ≤ ((v:ℝ)+b)^2 * wordCost C n m

end Parisi
