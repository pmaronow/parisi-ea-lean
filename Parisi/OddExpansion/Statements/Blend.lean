module
public import Parisi.OddExpansion.Statements.Finite

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

variable {d : Dim} {L : Side} {X : Type}

def oeScaleList (a : ℝ) (l : List (ℝ × X)) : List (ℝ × X) :=
  l.map (fun u => (a*u.1, u.2))

def oeMixList (a b : ℝ) (l k : List (ℝ × X)) : List (ℝ × X) :=
  oeScaleList a l ++ oeScaleList b k

def oeScaleAtoms (a : ℝ) (U : Form d L) : List (Atom d L) :=
  U.atoms.map (fun z => {z with scalar := a * z.scalar})

def oeMixForm (a b : ℝ) (U V : Form d L) : Form d L :=
  ⟨max U.width V.width, oeScaleAtoms a U ++ oeScaleAtoms b V⟩

def oeBlend (a b : ℝ) (E G : Expansion d L) : Expansion d L :=
  ⟨oeMixList a b E.children G.children, oeMixList a b E.signals G.signals,
    oeMixForm a b E.correction G.correction⟩

def oeZero (d : Dim) (L : Side) : Expansion d L := ⟨[], [], ⟨0, []⟩⟩

def oeListRules (a b : ℝ) (l k : List (ℝ × X)) : Prop :=
  let h := oeMixList a b l k
  (∀ z ∈ h, (∃ u ∈ l, z.2 = u.2) ∨ (∃ u ∈ k, z.2 = u.2)) ∧
  mass h = |a| * mass l + |b| * mass k ∧
  (∀ f : X → ℝ, evalList h f = a * evalList l f + b * evalList k f) ∧
  ∀ P : X → Bool, mass (h.filter (fun z => P z.2)) =
    |a| * mass (l.filter (fun z => P z.2)) + |b| * mass (k.filter (fun z => P z.2))

def oeFormRules (a b : ℝ) (U V : Form d L) : Prop :=
  let H := oeMixForm a b U V
  H.mass = |a| * U.mass + |b| * V.mass ∧
  (∀ σ x, H.value σ x = a * U.value σ x + b * V.value σ x) ∧
  ∀ n R, U.Valid n R → V.Valid n R → H.Valid n R

def oeRules (a b : ℝ) (E G : Expansion d L) : Prop :=
  oeListRules a b E.children G.children ∧ oeListRules a b E.signals G.signals ∧
    oeFormRules a b E.correction G.correction

def oeListScaleStatement : Prop :=
  ∀ (X : Type) (l : List (ℝ × X)) (a : ℝ),
    mass (oeScaleList a l) = |a| * mass l ∧
    (∀ f : X → ℝ, evalList (oeScaleList a l) f = a * evalList l f) ∧
    ∀ P : X → Bool, (oeScaleList a l).filter (fun z => P z.2) =
      oeScaleList a (l.filter (fun z => P z.2))

def oeListRulesStatement : Prop :=
  ∀ (X : Type) (a b : ℝ) (l k : List (ℝ × X)), oeListRules a b l k

def oeFormRulesStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a b : ℝ) (U V : Form d L), oeFormRules a b U V

def oeRulesStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a b : ℝ) (E G : Expansion d L), oeRules a b E G

def oeValidMonoStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Form d L) (n R k S : ℕ), n ≤ k → R ≤ S →
    G.Valid n R → G.Valid k S

def oeNodeMonoStatement : Prop :=
  ∀ (d : Dim) (L : Side) (N : Node d L) (r : Torus d L) (n v R k u S : ℕ),
    n ≤ k → v ≤ u → R ≤ S → N.OK r n v R → N.OK r k u S

def oeCorrectionLinearStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), oeLaw p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (k : ℕ) (U V : Form d L) (a b : ℝ),
      FieldFirst k U.value → FieldFirst k V.value → oeFormRules a b U V →
      expect p i B (fun σ => (oeMixForm a b U V).value σ 0) =
        a * expect p i B (fun σ => U.value σ 0) + b * expect p i B (fun σ => V.value σ 0)

def oeRegularLinearStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a b : ℝ) (E G : Expansion d L)
    (p : Parameters) (i : System) (F : Field d L),
    (oeBlend a b E G).regular p i F = a * E.regular p i F + b * G.regular p i F

def oePinLinearStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), oeLaw p d L →
    ∀ (a b : ℝ) (E G : Expansion d L) (k R : ℕ),
    E.correction.Valid k R → G.correction.Valid k R →
    ∀ (i : System) (B : Finset (Torus d L)) (F : Form d L),
      (oeBlend a b E G).pinnedAt p i B F = a * E.pinnedAt p i B F + b * G.pinnedAt p i B F

end Parisi
