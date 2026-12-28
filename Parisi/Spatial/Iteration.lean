module
public import Parisi.Spatial.Expansion

@[expose] public section
noncomputable section
open Filter
namespace Parisi.Spatial

variable {d : Dim} {L : Side}

structure Component (d : Dim) (L : Side) where
  form : Form d L
  b : Torus d L
  s : Torus d L

def decomposeOdd (d : Dim) (L : Side) : Prop :=
  ∀ (n R : ℕ) (r : Torus d L) (ψ : Form d L), 1 ≤ n → radius r ≤ R →
    ψ.Small n R → IsOdd r ψ.value →
    ∃ l : List (ℝ × Component d L), mass l ≤ ψ.width ∧
      (∀ σ y, ψ.value σ y = evalList l (fun a => a.form.value σ y)) ∧
      ∀ a ∈ l, let u := a.2
               u.s ≠ 0 ∧ u.b + u.b + u.s = r ∧ radius u.b ≤ R ∧ radius u.s ≤ 3*R ∧
               u.form.Small n (2*R) ∧ u.form.width ≤ ψ.width ∧
               IsOdd r u.form.value ∧ antisymmetric u.form u.b u.s

def momentRange (d : Dim) (m : ℕ) : Prop :=
  4 ≤ m ∧ (m : ℝ) ≤ Real.rpow (Real.log d.val) (1/6:ℝ)

def stepOK (N : Node d L) (r : Torus d L) (m n v R : ℕ) : Prop :=
  momentRange d m ∧ 1 ≤ n ∧ 1 ≤ v ∧ radius r ≤ R ∧ N.OK r n v R ∧
    ends N.chain ∧ len N.chain < 4*m ∧ smallSite d v (4*m)

def outcome (C : ℝ) (E : Expansion d L) (N : Node d L) (r : Torus d L)
    (m n v R : ℕ) : Prop :=
  let j := len N.chain
  mass (E.children.filter (fun a => decide (len a.2.chain = j+1))) ≤ v * wordCost C n m ∧
  mass (E.children.filter (fun a => decide (len a.2.chain < j))) ≤
    v * shortSize m v / d.val ∧
  (∀ a ∈ E.children, a.2.OK r (n+4*m) (N.width+6*m) (8*R+4*m+3) ∧
    ends a.2.chain ∧ (len a.2.chain = j+1 ∨ len a.2.chain < j))

def weightedError (p : Parameters) (i : System) (F : Field d L) (j m : ℕ) : ℝ :=
  wRow d j * osc p i F +
    w d j * (Real.sqrt (g p d L i) + hMoment p d L i m) * rms p i F

def oneStep (p : Parameters) (C : ℝ) (d : Dim) (L : Side) : Prop :=
  ∀ (N : Node d L) (r : Torus d L) (m n v R : ℕ), stepOK N r m n v R →
    ∃ E : Expansion d L, outcome C E N r m n v R ∧
      ∀ i (F : Field d L), FieldFirst n F →
        |N.eval p i F - E.regular p i F| ≤ (v:ℝ)^2 * wordCost C n m *
          (1 + 3*(R:ℝ))^m * weightedError p i F (len N.chain) m

def pinInput (B : Finset (Torus d L)) (N : Node d L) (F : Form d L)
    (r : Torus d L) (A m n v R : ℕ) : Prop :=
  nearPins B ∧ extended d A m B.card n v R ∧ radius r ≤ R ∧
    F.Small n R ∧ N.OK r n v R ∧ F.width + N.width ≤ v ∧
    0 < len N.chain ∧ len N.chain ≤ 4*m

def oneStepPin (p : Parameters) (C D : ℝ) (A : ℕ) (d : Dim) (L : Side) : Prop :=
  ∀ (B : Finset (Torus d L)) (N : Node d L) (F : Form d L) (r : Torus d L)
    (m n v R : ℕ), pinInput B N F r A m n v R → stepOK N r m n v R → starts N.chain →
    ∃ E : Expansion d L, outcome C E N r m n v R ∧
      (∀ a ∈ E.children, 0 < len a.2.chain ∧ starts a.2.chain) ∧
      (∀ a ∈ E.signals, a.2.OK r m (n+4*m) (N.width+6*m) (8*R+4*m+3) ∧
        0 < len a.2.chain ∧ radius a.2.shift.b ≤ 3*R ∧ radius a.2.shift.s ≤ 3*R) ∧
      mass E.signals ≤ v * wordCost C n m ∧
      E.correction.Valid (n+4*m) (8*R+4*m+3) ∧ E.correction.width ≤ v+6*m ∧
      E.correction.mass ≤ ((v:ℝ) + B.card)^2 * wordCost C n m ∧
      ∀ i, |N.pin p i B F - E.pinnedAt p i B F| ≤
        budget d D m * eta d * hMoment p d L i m

def Xi (m n v R : ℕ) : ℝ :=
  Real.exp ((m : ℝ)^4) * ((n:ℝ) + v)^(m^3) * (1 + (R:ℝ))^m

def iterTest (p : Parameters) (C : ℝ) (d : Dim) (L : Side) : Prop :=
  ∀ (N : Node d L) (r : Torus d L) (m n v R : ℕ),
    1 ≤ n → 1 ≤ v → radius r ≤ R → N.OK r n v R → len N.chain ≤ 4*m →
    momentRange d m → (v:ℝ) ≤ Real.rpow d.val (1/8:ℝ) →
    ∀ i (F : Field d L), FieldFirst n F →
      |N.eval p i F| ≤ Real.rpow (Xi m n v R) C * weightedError p i F (len N.chain) m

def growRadius (c m R : ℕ) : ℕ := ⌈Real.exp ((c:ℝ) * (m:ℝ)^2)⌉₊ * (2+R)

def enlarge (c m n : ℕ) : ℕ := n + c*m^3

def iterPin (p : Parameters) (c : ℕ) (D : ℝ) (A : ℕ) (d : Dim) (L : Side) : Prop :=
  ∀ (B : Finset (Torus d L)) (N : Node d L) (F : Form d L) (r : Torus d L)
    (m n v R : ℕ), pinInput B N F r A m n v R →
    let n' := enlarge c m n
    let v' := enlarge c m v
    let R' := growRadius c m R
    ∃ E : Expansion d L, E.children = [] ∧
      (∀ a ∈ E.signals, 0 < len a.2.chain ∧ a.2.OK r m n' v' R' ∧
        F.width + chainWidth a.2.chain ≤ v') ∧
      mass E.signals ≤ budget d D m ∧
      E.correction.Valid n' R' ∧ E.correction.width ≤ v' ∧
      E.correction.mass ≤ budget d D m ∧
      ∀ i, |N.pin p i B F - E.pinnedAt p i B F| ≤
        budget d D m * eta d * hMoment p d L i m

def moments (p : Parameters) (C : ℝ) (d : Dim) (L : Side) : Prop :=
  ∀ (m : ℕ), momentRange d m → ∀ i : System,
    (∀ s : Torus d L, s ≠ 0 →
      rowMoment p i m s ≤ Real.exp (C * (m:ℝ)^5) *
        (1 + (radius s:ℝ))^(2*m) * Real.rpow d.val (-(m:ℝ))) ∧
    hMoment p d L i m ≤ Real.exp (C * (m:ℝ)^5) * Real.rpow d.val (-(m:ℝ)/2)

def pairingBound (p : Parameters) (D : ℝ) (A : ℕ) (d : Dim) (L : Side) : Prop :=
  ∀ (m n v R : ℕ) (B : Finset (Torus d L)),
    nearPins B → extended d A m B.card n v R → ∀ i : System,
    (∀ (F : Form d L) (e : Emission d L) (r : Torus d L),
      F.Small n R → e.OK r m n v R → F.width + chainWidth e.chain ≤ v →
      |pinnedPair p i B F e.chain e.shift.field| ≤
        budget d D m * w d (len e.chain) * g p d L i + Real.rpow d.val (D-m)) ∧
    (symmetricPins B →
      |expect p i B (fun σ => gradLo d L σ 0 * gradHi d L σ 0)| ≤
        budget d D m * eta d * g p d L i + Real.rpow d.val (D-m))

end Parisi.Spatial
