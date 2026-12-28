module
public import Parisi.OddExpansion.Statements.Budgets
public import Parisi.OddExpansion.Statements.High

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def oeNode (N : Node d L) (u : Component d L) : Node d L := ⟨N.chain, u.form⟩

def oePart (N : Node d L) (r : Torus d L) (n R : ℕ) (u : Component d L) : Prop :=
  u.s ≠ 0 ∧ u.b + u.b + u.s = r ∧ radius u.b ≤ R ∧ radius u.s ≤ 3*R ∧
  u.form.Small n (2*R) ∧ u.form.width ≤ N.input.width ∧
  IsOdd r u.form.value ∧ antisymmetric u.form u.b u.s

def oeParts (N : Node d L) (r : Torus d L) (n v R : ℕ)
    (l : List (ℝ × Component d L)) : Prop :=
  0 ≤ mass l ∧ mass l ≤ v ∧
  (∀ σ y, N.input.value σ y = evalList l (fun u => u.form.value σ y)) ∧
  ∀ a ∈ l, oePart N r n R a.2

def oePartsStatement : Prop :=
  ∀ (d : Dim) (L : Side), decomposeOdd d L →
    ∀ (N : Node d L) (r : Torus d L) (m n v R : ℕ), stepOK N r m n v R →
      ∃ l, oeParts N r n v R l

def oeOrientStatement : Prop :=
  ∀ (d : Dim) (L : Side) (N : Node d L) (r : Torus d L) (m n v R : ℕ)
    (u : Component d L), stepOK N r m n v R → oePart N r n R u →
    (oeNode N u).width ≤ N.width ∧ oriented (oeNode N u) m n v R u.b u.s

def oeOrientPinStatement : Prop :=
  ∀ (d : Dim) (L : Side) (N : Node d L) (r : Torus d L) (A m n v R : ℕ)
    (u : Component d L) (B : Finset (Torus d L)) (F : Form d L),
    stepOK N r m n v R → pinInput B N F r A m n v R → starts N.chain →
    oePart N r n R u →
    (oeNode N u).width ≤ N.width ∧ orientedPin (oeNode N u) A m n v R u.b u.s B F

def oeApplySumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (N : Node d L) (l : List (ℝ × Component d L)),
    (∀ σ y, N.input.value σ y = evalList l (fun u => u.form.value σ y)) →
    ∀ (σ : Config d L) (x : Torus d L) (z : ℝ),
      z * applyChain N.chain N.input.value σ x =
        evalList l (fun u => z * applyChain N.chain u.form.value σ x)

def oeExpectSumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters), oeLaw p d L →
    ∀ (X : Type) (l : List (ℝ × X)) (n : ℕ) (i : System) (B : Finset (Torus d L))
      (f : Test d L) (g : X → Test d L), First n f → (∀ a ∈ l, First n (g a.2)) →
      (∀ σ, f σ = evalList l (fun u => g u σ)) →
      expect p i B f = evalList l (fun u => expect p i B (g u))

def oeMeanSumStatement : Prop :=
  ∀ (d : Dim) (L : Side) (X : Type) (l : List (ℝ × X)) (f : X → Torus d L → ℝ),
    mean (fun x => evalList l (fun u => f u x)) = evalList l (fun u => mean (f u))

def oeAtSiteStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), oeLaw p d L →
    ∀ (N : Node d L) (r : Torus d L) (m n v R : ℕ) (l : List (ℝ × Component d L)),
      stepOK N r m n v R → oeParts N r n v R l →
      ∀ (i : System) (B : Finset (Torus d L)) (F : Field d L), FieldFirst n F →
      ∀ x : Torus d L,
        expect p i B (fun σ => F σ x * applyChain N.chain N.input.value σ x) =
          evalList l (fun u => expect p i B (fun σ => F σ x * applyChain N.chain u.form.value σ x))

def oeRootStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), oeLaw p d L →
    ∀ (N : Node d L) (r : Torus d L) (m n v R : ℕ) (l : List (ℝ × Component d L)),
      stepOK N r m n v R → oeParts N r n v R l →
      (∀ (i : System) (F : Field d L), FieldFirst n F →
        N.eval p i F = evalList l (fun u => (oeNode N u).eval p i F)) ∧
      ∀ (i : System) (B : Finset (Torus d L)) (F : Form d L), F.Small n R →
        N.pin p i B F = evalList l (fun u => (oeNode N u).pin p i B F)

def oeFreeOne (p : Parameters) (C : ℝ) (N : Node d L) (r : Torus d L)
    (m n v R : ℕ) (u : Component d L) : Prop :=
  ∃ E, oePack C 1 E N r m n v R ∧ ∀ (i : System) (F : Field d L), FieldFirst n F →
    |(oeNode N u).eval p i F - E.regular p i F| ≤ oeFreeRate p C i F (len N.chain) m n v R

def oePinOne (p : Parameters) (C S T : ℝ) (N : Node d L) (r : Torus d L)
    (m n v R : ℕ) (B : Finset (Torus d L)) (F : Form d L) (u : Component d L) : Prop :=
  ∃ E, oePack C 1 E N r m n v R ∧ oeExtra C 1 E N r m n v R B.card ∧
    ∀ i, |(oeNode N u).pin p i B F - E.pinnedAt p i B F| ≤ oePinRate p S T d L i m

def oeFreeComponentStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (c : ℝ), 0 < c →
    oeLaw p d L → oeEta d → chainFacts d L → (∀ i, highFacts p i d L) →
    shortFacts p d L → taylorFacts p c d L →
    ∀ (N : Node d L) (r : Torus d L) (m n v R : ℕ),
      stepOK N r m n v R → oeFloor d L m →
      ∀ u, oePart N r n R u → oeFreeOne p (oeCost c) N r m n v R u

def oePinComponentStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (c S T : ℝ) (A : ℕ),
    0 < c → 0 < S → 0 < T → oeLaw p d L → shortPinFacts p S A d L → taylorPinFacts p c T A d L →
    ∀ (B : Finset (Torus d L)) (N : Node d L) (F : Form d L) (r : Torus d L) (m n v R : ℕ),
      pinInput B N F r A m n v R → stepOK N r m n v R → starts N.chain → oeFloor d L m →
      ∀ u, oePart N r n R u → oePinOne p (oeCost c) S T N r m n v R B F u

end Parisi
