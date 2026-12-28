module
public import Parisi.Spatial.Fields

@[expose] public section
noncomputable section
open Filter
namespace Parisi.Spatial

variable {d : Dim} {L : Side}

def shiftPins (x : Torus d L) (B : Finset (Torus d L)) : Finset (Torus d L) :=
  B.image fun z => x + z

def interaction (N : Node d L) (F : Field d L) (x y : Torus d L) : Test d L :=
  fun σ => F σ x * matrix N.chain σ false x y * N.input.value σ y

def exchange (p : Parameters) (i : System) (B : Finset (Torus d L))
    (N : Node d L) (F : Field d L) (b s : Torus d L) : ℝ :=
  mean fun x => ∑ y, expect p i (shiftPins x B) (fun σ =>
    interaction N F x y σ - oneSwap b s y (interaction N F x y) σ)

def pinTail (p : Parameters) (i : System) (B : Finset (Torus d L)) (n m : ℕ)
    (N : Node d L) (F : Form d L) (b s : Torus d L) (k : ℕ) : ℝ :=
  bin n k * |mean (fun x =>
    ∑ y, if y + b ∈ shiftPins x B ∨ y + b + s ∈ shiftPins x B then 0 else
      taylorTail p i m (y+b) s (fun σ =>
        hits n k (shiftPins x B) σ * interaction N F.value x y σ))|

def wordCost (C : ℝ) (n m : ℕ) : ℝ := (C * (n+m : ℕ))^(4*m)

def tailFacts (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (i : System) : Prop :=
  ∀ (m n : ℕ) (b s : Torus d L), 4 ≤ m → 1 ≤ n → s ≠ 0 →
    ∀ U W : Field d L, FieldFirst n U → FieldFirst n W →
      |mean (fun y => taylorTail p i m (y+b) s (fun σ => U σ y))| ≤
        wordCost C n m * (1 + (radius s:ℝ))^m *
          (hMoment p d L i m * (rms p i U + rms p i W) +
            mean (fun y => expect p i ∅ (fun σ =>
              |oneSwap b s y (fun τ => U τ y) σ - W σ y|)))

def tailSize (p : Parameters) (C : ℝ) (i : System) (F : Field d L)
    (m n j R : ℕ) : ℝ :=
  wordCost C n m * (1 + 3 * (R:ℝ))^m *
    (wRow d j * osc p i F + w d j * hMoment p d L i m * rms p i F)

def oddTail (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (i : System) : Prop :=
  ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L), oriented N m n v R b s →
    ∀ F : Field d L, FieldFirst n F →
      |mean (fun x => ∑ y, taylorTail p i m (y+b) s (interaction N F x y))| ≤
        tailSize p C i F m n (len N.chain) R

def orientedPin (N : Node d L) (A m n v R : ℕ) (b s : Torus d L)
    (B : Finset (Torus d L)) (F : Form d L) : Prop :=
  oriented N m n v R b s ∧ nearPins B ∧ extended d A m B.card n v R ∧
  F.Small n R ∧ F.width + N.width ≤ v ∧ 0 < len N.chain ∧ starts N.chain

def pinnedTail (p : Parameters) (D : ℝ) (A : ℕ) (d : Dim) (L : Side) (i : System) : Prop :=
  ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L)
    (B : Finset (Torus d L)) (F : Form d L), orientedPin N A m n v R b s B F →
    let f := pinTail p i B n m N F b s
    Summable f ∧ (∑' k, f k) ≤ budget d D m * eta d * hMoment p d L i m

structure Emission (d : Dim) (L : Side) where
  chain : Chain d L
  shift : Shift d L

def Emission.OK (e : Emission d L) (r : Torus d L) (m n v R : ℕ) : Prop :=
  chainOK e.chain r n R ∧ chainWidth e.chain ≤ v ∧ len e.chain ≤ 4*m ∧
  e.shift.OK r n R

structure Expansion (d : Dim) (L : Side) where
  children : List (ℝ × Node d L)
  signals : List (ℝ × Emission d L)
  correction : Form d L

def mass {X : Type} (l : List (ℝ × X)) : ℝ := (l.map fun a => |a.1|).sum

def evalList {X : Type} (l : List (ℝ × X)) (f : X → ℝ) : ℝ :=
  (l.map fun a => a.1 * f a.2).sum

def Expansion.regular (E : Expansion d L) (p : Parameters) (i : System) (F : Field d L) : ℝ :=
  evalList E.children (fun N => N.eval p i F)

def Expansion.signalsAt (E : Expansion d L) (p : Parameters) (i : System) (F : Field d L) : ℝ :=
  evalList E.signals (fun e => pairing p i F e.chain e.shift.field)

def Expansion.pinnedAt (E : Expansion d L) (p : Parameters) (i : System)
    (B : Finset (Torus d L)) (F : Form d L) : ℝ :=
  evalList E.children (fun N => N.pin p i B F) +
    evalList E.signals (fun e => pinnedPair p i B F e.chain e.shift.field) +
    expect p i B (fun σ => E.correction.value σ 0) / d.val

def shortSize (m v : ℕ) : ℝ := (v : ℝ) * 2^(4*m+2)

def shortenOK (E : Expansion d L) (N : Node d L) (r : Torus d L) (m n v R : ℕ) : Prop :=
  E.signals = [] ∧ mass E.children ≤ shortSize m v / d.val ∧
    ∀ a ∈ E.children, a.2.OK r n N.width (8*R+4*m) ∧
      len a.2.chain < len N.chain ∧ ends a.2.chain

def shortFacts (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L), oriented N m n v R b s →
    ∃ E : Expansion d L, shortenOK E N (b+b+s) m n v R ∧
    ∀ i (F : Field d L), FieldFirst n F →
      |2 * N.eval p i F - exchange p i ∅ N F b s - E.regular p i F| ≤
        3 * wRow d (len N.chain) * osc p i F + shortSize m v * Real.sqrt (rho d L) * rms p i F

def shortPinFacts (p : Parameters) (D : ℝ) (A : ℕ) (d : Dim) (L : Side) : Prop :=
  ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L)
    (B : Finset (Torus d L)) (F : Form d L), orientedPin N A m n v R b s B F →
    ∃ E : Expansion d L, shortenOK E N (b+b+s) m n v R ∧
      (∀ a ∈ E.children, 0 < len a.2.chain ∧ starts a.2.chain) ∧
      E.correction.Valid n (8*R+4*m) ∧ E.correction.width ≤ v ∧
      E.correction.mass ≤ shortSize m v ∧
      ∀ i, |2 * N.pin p i B F - exchange p i B N F.value b s - E.pinnedAt p i B F| ≤
        budget d D m * Real.sqrt (rho d L)

def taylorOK (C : ℝ) (E : Expansion d L) (N : Node d L) (r : Torus d L) (m n R : ℕ) : Prop :=
  mass E.children ≤ 2 * wordCost C n m ∧ mass E.signals ≤ wordCost C n m ∧
  (∀ a ∈ E.children,
    a.2.OK r (n+4*m) (N.width+6*m) (8*R+4*m+3) ∧ len a.2.chain = len N.chain + 1 ∧
      ends a.2.chain ∧ (0 < len N.chain → starts N.chain → starts a.2.chain)) ∧
  (∀ a ∈ E.signals,
    a.2.OK r m (n+4*m) (N.width+6*m) (8*R+4*m+3) ∧
    len a.2.chain = len N.chain ∧ radius a.2.shift.b ≤ R ∧ radius a.2.shift.s ≤ 3*R)

def taylorFacts (p : Parameters) (C : ℝ) (d : Dim) (L : Side) : Prop :=
  ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L), oriented N m n v R b s →
    ∃ E : Expansion d L, taylorOK C E N (b+b+s) m n R ∧
      ∀ i (F : Field d L), FieldFirst n F →
        |exchange p i ∅ N F b s - E.regular p i F - E.signalsAt p i F| ≤
          tailSize p C i F m n (len N.chain) R

def taylorPinFacts (p : Parameters) (C D : ℝ) (A : ℕ) (d : Dim) (L : Side) : Prop :=
  ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L)
    (B : Finset (Torus d L)) (F : Form d L), orientedPin N A m n v R b s B F →
    ∃ E : Expansion d L, taylorOK C E N (b+b+s) m n R ∧
      E.correction.Valid (n+4*m) (8*R+4*m+3) ∧ E.correction.width ≤ v+4*m ∧
      E.correction.mass ≤ B.card * wordCost C n m ∧
      ∀ i, |exchange p i B N F.value b s - E.pinnedAt p i B F| ≤
        budget d D m * (eta d * hMoment p d L i m + Real.sqrt (rho d L))

end Parisi.Spatial
