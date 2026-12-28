module
public import Parisi.ColumnSwap.Statements.Local
public import Parisi.Spatial.Expansion

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

namespace ColumnSwap
variable {d : Dim} {L : Side}

abbrev Kids (d : Dim) (L : Side) := List (ℝ × Node d L)

def result (N : Node d L) : Field d L := applyChain N.chain N.input.value

def combine (l : Kids d L) : Field d L := fun σ z => evalList l (fun N => result N σ z)

def rest (N : Node d L) (l : Kids d L) (b s : Torus d L) : Field d L :=
  fun σ => act (matrix N.chain σ - column N.chain b s σ) (N.input.value σ) - combine l σ

def child (N : Node d L) (r : Torus d L) (m n R : ℕ) (T : Node d L) : Prop :=
  T.OK r n N.width (localRad m R) ∧ len T.chain < len N.chain ∧ ends T.chain ∧
    (starts N.chain → 0 < len T.chain ∧ starts T.chain)

def goodList (N : Node d L) (r : Torus d L) (m n v R : ℕ) (l : Kids d L) : Prop :=
  mass l ≤ shortSize m v / d.val ∧ ∀ a ∈ l, child N r m n R a.2

def err (d : Dim) (L : Side) (m v : ℕ) : ℝ := shortSize m v * Real.sqrt (rho d L)

def boundedSq (a : ℝ) (W : Field d L) : Prop :=
  ∀ σ, sizeSq (W σ) ≤ a^2 * (Fintype.card (Torus d L) : ℝ)

def correctionOK (N : Node d L) (F : Form d L) (b s : Torus d L) (m n v R : ℕ)
    (U : Form d L) : Prop :=
  U.Valid n (localRad m R) ∧ U.width ≤ v ∧ U.mass ≤ shortSize m v ∧
    ∀ σ x, |action F N.chain N.input b s false σ x - U.value σ x / d.val| ≤ err d L m v

end ColumnSwap
open ColumnSwap

def csNormalizeStatement : Prop :=
  csFormBoundStatement → csScaleFormStatement →
  ∀ {d : Dim} {L : Side} (r : Torus d L) (n R k : ℕ) (a : ℝ) (G : Field d L),
    Rep n R k a G → IsOdd r G →
    ∃ (t : ℝ) (V : Form d L), |t| ≤ a ∧ V.Small n R ∧ V.width ≤ k ∧
      IsOdd r V.value ∧ ∀ σ z, G σ z = t * V.value σ z

def csAbsorbStatement : Prop :=
  ∀ {d : Dim} {L : Side} (r : Torus d L) (n R : ℕ) (C V : Form d L),
    C.Small n R → IsEven r C.value → V.Small n R → IsOdd r V.value →
    ∃ U : Form d L, U.Small n R ∧ U.width ≤ C.width + V.width ∧ IsOdd r U.value ∧
      ∀ σ z, U.value σ z = C.value σ z * V.value σ z

def csEndActionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (P : Chain d L) (C V U : Form d L),
    (∀ σ z, U.value σ z = C.value σ z * V.value σ z) →
    ∀ σ, applyChain (P ++ [.mult C]) V.value σ = applyChain P U.value σ

def csEndNodeStatement : Prop :=
  csAbsorbStatement → csEndActionStatement →
  ∀ {d : Dim} {L : Side} (r : Torus d L) (n R : ℕ) (P : Chain d L) (V : Form d L),
    chainOK P r n R → V.Small n R → IsOdd r V.value →
    ∃ T : Node d L, T.OK r n (chainWidth P + V.width) R ∧ ends T.chain ∧
      len T.chain = len P ∧ (0 < len P → starts P → starts T.chain) ∧
      ∀ σ, result T σ = applyChain P V.value σ

def csPieceActionStatement : Prop :=
  csActMulStatement →
  ∀ {d : Dim} {L : Side} (c : Cut d L) (ψ V : Form d L) (b s : Torus d L) (t : ℝ),
    (∀ σ z, action c.mid c.right ψ b s true σ z = t * V.value σ z) →
    ∀ σ z, act (piece b s σ true c) (ψ.value σ) z = t * applyChain c.left V.value σ z

def csChildStatement : Prop :=
  ∀ {d : Dim} {L : Side}, distOK d L → chainFacts d L →
    ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L), oriented N m n v R b s →
    ∀ c ∈ cuts N.chain, ∃ (t : ℝ) (T : Node d L),
      |t| ≤ 4 * c.mid.width * tailRate d (4*m) ∧ child N (b+b+s) m n R T ∧
      ∀ σ z, act (piece b s σ true c) (N.input.value σ) z = t * result T σ z

def csCollectStatement : Prop :=
  ∀ {d : Dim} {L : Side} (l : List (Cut d L)) (b s : Torus d L)
    (ψ : Form d L) (P : Node d L → Prop) (a : ℝ),
    (∀ c ∈ l, ∃ (t : ℝ) (T : Node d L), |t| ≤ 4 * c.mid.width * a ∧ P T ∧
      ∀ σ z, act (piece b s σ true c) (ψ.value σ) z = t * result T σ z) →
    ∃ k : Kids d L, mass k ≤ 4 * ((l.map fun c => c.mid.width).sum : ℕ) * a ∧
      (∀ e ∈ k, P e.2) ∧ ∀ σ, act (pieces l b s σ true) (ψ.value σ) = combine k σ

def csCostStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m k v : ℕ), k ≤ v →
    4 * k * tailRate d (4*m) ≤ shortSize m v / d.val ∧
    4 * k * dropRate d L (4*m) ≤ err d L m v ∧
    (d.val:ℝ) * (4 * k * tailRate d (4*m)) ≤ shortSize m v

def csRetainStatement : Prop :=
  ∀ {d : Dim} {L : Side}, distOK d L → chainFacts d L →
    ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L), oriented N m n v R b s →
      ∃ l : Kids d L, goodList N (b+b+s) m n v R l ∧
        ∀ σ, act (pieces (cuts N.chain) b s σ true) (N.input.value σ) = combine l σ

def csResidualStatement : Prop :=
  ∀ {d : Dim} {L : Side} (N : Node d L) (l : Kids d L) (b s : Torus d L) (a e : ℝ),
    (∀ σ z, |N.input.value σ z| ≤ 1) → a ≤ e →
    (∀ σ, OpBound (matrix N.chain σ - column N.chain b s σ -
      pieces (cuts N.chain) b s σ true) a) →
    (∀ σ, act (pieces (cuts N.chain) b s σ true) (N.input.value σ) = combine l σ) →
    boundedSq e (rest N l b s)

def csShortenStatement : Prop :=
  ∀ {d : Dim} {L : Side}, distOK d L → scalesOK d → chainFacts d L →
    ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L), oriented N m n v R b s →
      ∃ l : Kids d L, goodList N (b+b+s) m n v R l ∧ boundedSq (err d L m v) (rest N l b s)

def csRowErrorStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F ψ : Form d L) (Q : Chain d L) (b s : Torus d L) (a : ℝ),
    (∀ σ y, |ψ.value σ y| ≤ 1) →
    (∀ σ, sumsBound (deltaMat F.value b s σ
      (shifted Q b s σ false - shifted Q b s σ true)) a) →
    ∀ σ x, |action F Q ψ b s false σ x - action F Q ψ b s true σ x| ≤ a

def csCorrectionRepStatement : Prop :=
  ∀ {d : Dim} {L : Side}, distOK d L → chainFacts d L →
    ∀ (N : Node d L) (A m n v R : ℕ) (b s : Torus d L) (B : Finset (Torus d L))
      (F : Form d L), orientedPin N A m n v R b s B F →
      ∃ U : Form d L, U.Valid n (localRad m R) ∧ U.width ≤ v ∧ U.mass ≤ shortSize m v ∧
        ∀ σ x, U.value σ x / d.val = action F N.chain N.input b s true σ x

def csCorrectionErrorStatement : Prop :=
  ∀ {d : Dim} {L : Side}, chainFacts d L →
    ∀ (N : Node d L) (A m n v R : ℕ) (b s : Torus d L) (B : Finset (Torus d L))
      (F : Form d L), orientedPin N A m n v R b s B F →
      ∀ σ x, |action F N.chain N.input b s false σ x - action F N.chain N.input b s true σ x|
        ≤ err d L m v

def csCorrectionStatement : Prop :=
  ∀ {d : Dim} {L : Side}, distOK d L → chainFacts d L →
    ∀ (N : Node d L) (A m n v R : ℕ) (b s : Torus d L) (B : Finset (Torus d L))
      (F : Form d L), orientedPin N A m n v R b s B F →
      ∃ U : Form d L, correctionOK N F b s m n v R U

end Parisi
