module
public import Parisi.TaylorExpansion.Statements.Growth

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def tayFormFirst (d : Dim) (L : Side) : Prop :=
  ∀ (U : Form d L) (n R : ℕ), U.Valid n R → FieldFirst n U.value

def TayFormFirstStatement : Prop := ∀ d L, tayFormFirst d L

def tayChainFirst (d : Dim) (L : Side) : Prop :=
  ∀ (J : Chain d L) (r : Torus d L) (n R : ℕ), chainOK J r n R →
    ∀ x y, First n (fun σ => matrix J σ false x y)

def TayChainFirstStatement : Prop :=
  ∀ d L, tayFormFirst d L → tayChainFirst d L

def tayInteractionFirst (d : Dim) (L : Side) : Prop :=
  ∀ (N : Node d L) (r : Torus d L) (n v R : ℕ), N.OK r n v R →
    ∀ F : Field d L, FieldFirst n F → ∀ x y, First n (interaction N F x y)

def taySlots (d : Dim) (L : Side) : Prop :=
  tayFormFirst d L ∧ tayChainFirst d L ∧ tayInteractionFirst d L

def TaySlotsStatement : Prop := ∀ d L, taySlots d L

def tayListFirst (q : ℕ) (E : Expansion d L) : Prop :=
  (∀ a ∈ E.children, FieldFirst q (applyChain a.2.chain a.2.input.value)) ∧
  (∀ a ∈ E.signals, FieldFirst q (applyChain a.2.chain a.2.shift.field))

def TayListFirstStatement : Prop :=
  ∀ d L, taySlots d L → ∀ (C : ℝ) (E : Expansion d L) (N : Node d L)
    (r : Torus d L) (m n R : ℕ), taylorOK C E N r m n R → tayListFirst (n+4*m) E

def tayMain (p : Parameters) (i : System) (B : Finset (Torus d L))
    (N : Node d L) (F : Field d L) (P : Form d L) : ℝ :=
  -(mean fun x => ∑ y, expect p i (shiftPins x B) (fun σ =>
    interaction N F x y σ * P.value σ y))

def taySumAt (N : Node d L) (P : Form d L) : Field d L :=
  fun σ x => -(∑ y, matrix N.chain σ false x y * N.input.value σ y * P.value σ y)

def tayAverage (p : Parameters) (i : System) (B : Finset (Torus d L)) (f : Field d L) : ℝ :=
  mean fun x => expect p i (shiftPins x B) (fun σ => f σ x)

def tayGather (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (i : System) (B : Finset (Torus d L)) (N : Node d L) (r : Torus d L)
    (n v R q S : ℕ) (F : Field d L) (P : Form d L),
    N.OK r n v R → FieldFirst n F → n ≤ q → P.Valid q S →
    tayMain p i B N F P = tayAverage p i B (fun σ x => F σ x * taySumAt N P σ x)

def TayGatherStatement : Prop :=
  ∀ p d L, taySlots d L → tayLinear p d L → tayGather p d L

def tayListLinear (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (X : Type) (l : List (ℝ × X)) (g : X → Field d L)
    (q : ℕ) (F : Field d L) (i : System) (B : Finset (Torus d L)),
    FieldFirst q F → (∀ a ∈ l, FieldFirst q (g a.2)) →
    (∀ x, expect p i B (fun σ => F σ x * evalList l (fun a => g a σ x)) =
      evalList l (fun a => expect p i B (fun σ => F σ x * g a σ x))) ∧
    (mean fun x => expect p i B (fun σ => F σ x * evalList l (fun a => g a σ x))) =
      evalList l (fun a => mean fun x => expect p i B (fun σ => F σ x * g a σ x))

def TayListLinearStatement : Prop :=
  ∀ p d L, tayLinear p d L → tayListLinear p d L

def tayReadout (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (i : System) (E : Expansion d L) (q : ℕ), tayListFirst q E →
    (∀ F : Field d L, FieldFirst q F →
      tayAverage p i ∅ (fun σ x => F σ x * tayOutput E σ x) =
        E.regular p i F + E.signalsAt p i F) ∧
    ∀ (B : Finset (Torus d L)) (F : Form d L), FieldFirst q F.value →
      ∀ S : ℕ, E.correction.Valid q S →
      expect p i B (fun σ => F.value σ 0 * tayOutput E σ 0) +
        expect p i B (fun σ => E.correction.value σ 0) / d.val = E.pinnedAt p i B F

def TayReadoutStatement : Prop :=
  ∀ p d L, tayLinear p d L → tayListLinear p d L → tayReadout p d L

def tayMoves (f : Field d L) : Prop := ∀ σ x, f σ x = f (move σ x) 0

def tayStationary (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (i : System) (B : Finset (Torus d L)) (q : ℕ) (f : Field d L),
    First q (fun σ => f σ 0) → tayMoves f →
    tayAverage p i B f = expect p i B (fun σ => f σ 0)

def TayStationaryStatement : Prop :=
  GeometryStatement → ∀ p d L, auxFacts p d L → tayStationary p d L

def tayChainMove (d : Dim) (L : Side) : Prop :=
  ∀ (J : Chain d L) (σ : Config d L) (x y z : Torus d L),
    matrix J (move σ x) false y z = matrix J σ false (x+y) (x+z)

def TayChainMoveStatement : Prop :=
  ∀ d L, tayGConv d L → tayChainMove d L

def TayProductMoveStatement : Prop :=
  ∀ d L, taySlots d L → tayChainMove d L →
    ∀ (N : Node d L) (r : Torus d L) (n v R q S : ℕ) (F P : Form d L),
      N.OK r n v R → FieldFirst n F.value → n ≤ q → P.Valid q S →
      let f := fun σ x => F.value σ x * taySumAt N P σ x
      First q (fun σ => f σ 0) ∧ tayMoves f

def tayEvaluates (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (C : ℝ) (E : Expansion d L) (N : Node d L) (r : Torus d L) (m n v R : ℕ)
    (P : Form d L), N.OK r n v (2*R) → taylorOK C E N r m n R →
    P.Valid (n+4*m) (4*R+1) → tayOutput E = taySumAt N P →
    ∀ i : System,
    (∀ F : Field d L, FieldFirst n F →
      tayMain p i ∅ N F P = E.regular p i F + E.signalsAt p i F) ∧
    ∀ (B : Finset (Torus d L)) (F : Form d L), FieldFirst n F.value →
      E.correction.Valid (n+4*m) (8*R+4*m+3) →
      tayMain p i B N F.value P + expect p i B (fun σ => E.correction.value σ 0) / d.val =
        E.pinnedAt p i B F

def TayEvaluatesStatement : Prop :=
  GeometryStatement → ∀ p d L, SpectrumFacts d L → taySlots d L → tayLinear p d L →
    tayStationary p d L → tayEvaluates p d L

end Parisi
