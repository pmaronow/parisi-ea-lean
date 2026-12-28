module
public import Parisi.TaylorExpansion.Statements.Base

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def tayGKernel (d : Dim) (L : Side) : Prop :=
  let K := torusK d L
  ValidProfile K ∧ (∀ x, ∑ z, K x z = 1) ∧
    (∀ x y z, K (x+z) (y+z) = K x y) ∧
    (∀ x y, K x y ≠ 0 → radius y ≤ radius x + 1) ∧
    radius (0 : Torus d L) = 0

def TayGKernelStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side), tayGKernel d L

def tayGWeight (s z : Torus d L) : ℝ :=
  if z = 0 ∨ z = s then 0 else torusK d L 0 z - torusK d L s z

def tayGWeights (s : Torus d L) : Prop :=
  (∑ z, |tayGWeight s z|) ≤ 2 ∧
  (∀ z, tayGWeight s z ≠ 0 → radius z ≤ radius s + 1) ∧
  ∀ z, tayGWeight s (s-z) = -tayGWeight s z

def TayGWeightsStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayGKernel d L → ∀ s : Torus d L, s ≠ 0 → tayGWeights s

def tayGRowEq (s : Torus d L) : Prop :=
  ∀ (i j : ℕ) (σ : Config d L) (x : Torus d L),
    row s i j σ x = ∑ z, tayGWeight s z * u σ i j (x+z)

def TayGRowEqStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayGKernel d L → ∀ s : Torus d L, s ≠ 0 → tayGRowEq s

def TayGStencilStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayForms d L → ∀ (n R i j : ℕ) (c : Vec d L),
    i < n → j < n → (∑ z, |c z|) ≤ 2 → (∀ z, c z ≠ 0 → radius z ≤ R) →
    tayRep n 1 R 2 (fun σ x => ∑ z, c z * u σ i j (x+z))

def tayGPhi (b s : Torus d L) (a : ℕ × ℕ) : Field d L :=
  fun σ y => phiDiff s a.1 a.2 σ (y+b)

def tayGV (b s : Torus d L) (a : ℕ × ℕ) : Field d L :=
  fun σ y => row s a.1 a.2 σ (y+b)

def TayGPhiStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayForms d L → tayGKernel d L →
    ∀ (b s : Torus d L) (a : ℕ × ℕ) (n R : ℕ),
    radius b ≤ R → radius s ≤ 3*R → a.1 < n → a.2 < n →
    tayRep n 1 (4*R+1) 2 (tayGPhi b s a) ∧ IsOdd (b+b+s) (tayGPhi b s a)

def TayGRowOddStatement : Prop :=
  ∀ (d : Dim) (L : Side) (b s : Torus d L),
    tayGRowEq s → tayGWeights s → ∀ a : ℕ × ℕ, IsOdd (b+b+s) (tayGV b s a)

def tayGFactors (d : Dim) (L : Side) : Prop :=
  ∀ (b s : Torus d L) (a : ℕ × ℕ) (n R : ℕ),
    s ≠ 0 → radius b ≤ R → radius s ≤ 3*R → a.1 < n → a.2 < n →
    (tayRep n 1 (4*R+1) 2 (tayGPhi b s a) ∧ IsOdd (b+b+s) (tayGPhi b s a)) ∧
    (tayRep n 1 (4*R+1) 2 (tayGV b s a) ∧ IsOdd (b+b+s) (tayGV b s a))

def TayGFactorsStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side), tayForms d L → tayGFactors d L

def tayGSlots (n : ℕ) (w : TayWord) : Prop :=
  ∀ a ∈ w, a.1 < n ∧ a.2 < n ∧ a.1 ≠ a.2

def tayGProducts (d : Dim) (L : Side) : Prop :=
  ∀ (b s : Torus d L) (w : TayWord) (n R : ℕ),
    s ≠ 0 → radius b ≤ R → radius s ≤ 3*R → tayGSlots n w →
    let f : Field d L := fun σ y => tayWord w (y+b) s σ
    tayRep n (2*w.length) (4*R+1) (4^w.length) f ∧ IsEven (b+b+s) f

def TayGProductsStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayForms d L → tayGFactors d L → tayGProducts d L

def tayGScale (m : ℕ) : ℝ := 4^(2*m)

def TayGPolyStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayForms d L → tayGProducts d L →
    ∀ (b s : Torus d L) (n m R : ℕ), s ≠ 0 → radius b ≤ R → radius s ≤ 3*R →
    ∀ W : TayWords, (∀ a ∈ W, a.2.length < 2*m ∧ tayGSlots (n+4*m) a.2) →
    tayRep (n+4*m) (4*m) (4*R+1) (tayGScale m * mass W)
      (fun σ y => tayPoly W (y+b) s σ)

def tayGMultiplier (N : Node d L) (m n R : ℕ) (b s : Torus d L)
    (a : ℕ × ℕ) (w : TayWord) (M : Form d L) : Prop :=
  M.Small (n+4*m) (4*R+1) ∧ M.width ≤ N.input.width + 4*m ∧
    IsEven (b+b+s) M.value ∧ ∀ σ y,
      tayGScale m * M.value σ y =
        N.input.value σ y * tayGPhi b s a σ y * tayWord w (y+b) s σ

def TayGMultiplierStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayForms d L → tayGFactors d L → tayGProducts d L →
    ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L), oriented N m n v R b s →
    ∀ (a : ℕ × ℕ) (w : TayWord), (a :: w).length < 2*m →
      tayGSlots (n+4*m) (a :: w) → ∃ M : Form d L, tayGMultiplier N m n R b s a w M

def tayGConv (d : Dim) (L : Side) : Prop :=
  ∀ s x y b : Torus d L, convolve s false (x+b) (y+b) = convolve s false x y

def TayGConvStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayGKernel d L → SpectrumFacts d L → tayGConv d L

def tayGShift (b s : Torus d L) (a : ℕ × ℕ) : Shift d L := ⟨b, s, a.1, a.2⟩

def tayGInput (n R : ℕ) (b s : Torus d L) (a : ℕ × ℕ) (f : Form d L) : Prop :=
  f.Small n (4*R+1) ∧ f.width ≤ 1 ∧ IsOdd (b+b+s) f.value ∧
    ∀ σ y, tayGV b s a σ y =
      (tayGShift b s a).field σ y + 2 * act (convolve s) (f.value σ) y

def TayGInputStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayForms d L → tayGFactors d L → tayGConv d L → chainFacts d L →
    ∀ (b s : Torus d L) (a : ℕ × ℕ) (n R : ℕ),
    s ≠ 0 → radius b ≤ R → radius s ≤ 3*R → a.1 < n → a.2 < n →
    ∃ f : Form d L, tayGInput n R b s a f

def tayGChild (N : Node d L) (M f : Form d L) (s : Torus d L) : Node d L :=
  ⟨N.chain ++ [.mult M, .conv s], f⟩

def tayGSignal (N : Node d L) (M : Form d L) (b s : Torus d L) (a : ℕ × ℕ) :
    Emission d L :=
  ⟨N.chain ++ [.mult M], tayGShift b s a⟩

def tayGChildOK (N : Node d L) (r : Torus d L) (m n R : ℕ) (D : Node d L) : Prop :=
  D.OK r (n+4*m) (N.width+6*m) (8*R+4*m+3) ∧ len D.chain = len N.chain + 1 ∧
    ends D.chain ∧ (0 < len N.chain → starts N.chain → starts D.chain)

def tayGSignalOK (N : Node d L) (r : Torus d L) (m n R : ℕ) (E : Emission d L) : Prop :=
  E.OK r m (n+4*m) (N.width+6*m) (8*R+4*m+3) ∧
    len E.chain = len N.chain ∧ radius E.shift.b ≤ R ∧ radius E.shift.s ≤ 3*R

def TayGAppendStatement : Prop :=
  ∀ (d : Dim) (L : Side) (N : Node d L) (m n v R : ℕ) (b s : Torus d L),
    oriented N m n v R b s →
    ∀ (a : ℕ × ℕ) (w : TayWord) (M f : Form d L), tayGSlots (n+4*m) (a :: w) →
      tayGMultiplier N m n R b s a w M → tayGInput (n+4*m) R b s a f →
      tayGChildOK N (b+b+s) m n R (tayGChild N M f s) ∧
      tayGSignalOK N (b+b+s) m n R (tayGSignal N M b s a)

def tayGAction (d : Dim) (L : Side) : Prop :=
  ∀ (J : Chain d L) (M : Form d L) (s : Torus d L) (f : Field d L) (σ : Config d L) x,
    applyChain (J ++ [.mult M]) f σ x =
      (∑ y, matrix J σ false x y * M.value σ y * f σ y) ∧
    applyChain (J ++ [.mult M, .conv s]) f σ x =
      ∑ y, matrix J σ false x y * M.value σ y * act (convolve s) (f σ) y

def TayGActionStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayGAction d L

def tayGIdentity (N : Node d L) (m : ℕ) (b s : Torus d L)
    (w : TayWord) (D : Node d L) (E : Emission d L) : Prop :=
  ∀ σ x, 2 * tayGScale m * applyChain D.chain D.input.value σ x +
      tayGScale m * applyChain E.chain E.shift.field σ x =
    -(∑ y, matrix N.chain σ false x y * N.input.value σ y * tayWord w (y+b) s σ)

def TayGIdentityStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayGAction d L →
    ∀ (N : Node d L) (m n R : ℕ) (b s : Torus d L) (a : ℕ × ℕ)
      (w : TayWord) (M f : Form d L),
    tayGMultiplier N m n R b s a w M → tayGInput (n+4*m) R b s a f →
    tayGIdentity N m b s (a :: w) (tayGChild N M f s) (tayGSignal N M b s a)

def tayGEach (N : Node d L) (m n R : ℕ) (b s : Torus d L) : Prop :=
  ∀ w : TayWord, 0 < w.length → w.length < 2*m → tayGSlots (n+4*m) w →
    ∃ (D : Node d L) (E : Emission d L),
      tayGChildOK N (b+b+s) m n R D ∧ tayGSignalOK N (b+b+s) m n R E ∧
      tayGIdentity N m b s w D E

def TayGEachStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayForms d L → tayGFactors d L → tayGProducts d L →
    tayGConv d L → chainFacts d L →
    ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L),
      oriented N m n v R b s → tayGEach N m n R b s

def TayGListStatement : Prop :=
  ∀ (d : Dim) (L : Side) (N : Node d L) (m n R : ℕ) (b s : Torus d L),
    tayGEach N m n R b s → ∀ W : TayWords,
    (∀ a ∈ W, 0 < a.2.length ∧ a.2.length < 2*m ∧ tayGSlots (n+4*m) a.2) →
    ∃ E : Expansion d L,
      mass E.children = 2 * (tayGScale m * mass W) ∧
      mass E.signals = tayGScale m * mass W ∧
      (∀ a ∈ E.children, tayGChildOK N (b+b+s) m n R a.2) ∧
      (∀ a ∈ E.signals, tayGSignalOK N (b+b+s) m n R a.2) ∧
      ∀ σ x, tayOutput E σ x =
        -(∑ y, matrix N.chain σ false x y * N.input.value σ y * tayPoly W (y+b) s σ)

def TayGBudgetStatement : Prop :=
  ∀ (C : ℝ) (n m : ℕ) (W : TayWords), tayWordsOK C n m W →
    tayGScale m * mass W ≤ wordCost (2*C) n m ∧
    2 * (tayGScale m * mass W) ≤ 2 * wordCost (2*C) n m

end Parisi
