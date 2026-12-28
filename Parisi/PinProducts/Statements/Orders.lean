module
public import Parisi.PinProducts.Statements.Base

@[expose] public section
noncomputable section
open scoped Classical
namespace Parisi
open Spatial
namespace PP

variable {d : Dim} {L : Side} {j : ℕ}

def index (B U : Finset (Torus d L)) (x : B) : ℕ := if x.val ∈ U then 1 else 0

abbrev Block (B : Finset (Torus d L)) := {A : Finset (Torus d L) // A ⊆ B ∧ A.Nonempty}
abbrev Order (B : Finset (Torus d L)) := Σ j : ℕ, Fin j → Block B

def sets {B : Finset (Torus d L)} (D : Fin j → Block B) (l : Fin j) := (D l).val

def orders (B U : Finset (Torus d L)) : Finset (Order B) :=
  (Finset.range (U.card + 1)).sigma fun _ => Finset.univ.filter fun D => Cover U (sets D)

def blockTerm (p : Parameters) (i : System) (B last : Finset (Torus d L))
    (D : Fin j → Finset (Torus d L)) (e : Env d L) : ℝ :=
  avg (G p i B e) last * ∏ l, numerator p i B (fun _ => 1) e (D l)

def sumRule (B : Finset (Torus d L)) (S : Fin j → Finset (Torus d L)) : Prop :=
  ∀ (f : Order B → ℝ) (a : ℝ), (∀ r ∈ orders B (total S),
    f r = if Same S (sets r.2) then (-1:ℝ)^j * a else 0) →
    (∑ r ∈ orders B (total S), f r) = (-1:ℝ)^j * (j.factorial : ℝ) * a

end PP

def PPSizeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S T : Fin k → Finset (Torus d L)), Blocks B S T →
      PP.total S ⊆ B ∧ k ≤ (PP.total S).card ∧ Function.Injective S

def PPDegreeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B U : Finset (Torus d L)), U ⊆ B →
    (∑ x, PP.index B U x) = U.card

def PPCoverTestStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B U : Finset (Torus d L)), U ⊆ B →
    ∀ (j : ℕ) (D : Fin j → PP.Block B),
      (∀ x : B, (∑ l, if x.val ∈ (D l).val then 1 else 0) = PP.index B U x) ↔
        PP.Cover U (PP.sets D)

def PPSquarefreeStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side)
    (B U last : Finset (Torus d L)) (e : Env d L),
    (∀ A, numerator p i B (PP.test B last) e A =
      if A = ∅ then PP.avg (PP.G p i B e) last else 0) →
    (∑ x, PP.index B U x) = U.card →
    (∀ (j : ℕ) (D : Fin j → PP.Block B),
      (∀ x : B, (∑ l, if x.val ∈ (D l).val then 1 else 0) = PP.index B U x) ↔
        PP.Cover U (PP.sets D)) →
    coeff p i B (PP.test B last) (PP.index B U) e =
      ∑ r ∈ PP.orders B U, (-1:ℝ)^r.1 * PP.blockTerm p i B last (PP.sets r.2) e

def PPPermImageStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S T : Fin k → Finset (Torus d L)), Blocks B S T → k ≤ (PP.total S).card →
    Function.Injective S →
    ∃ u : Equiv.Perm (Fin k) → PP.Order B, Function.Injective u ∧
      (PP.orders B (PP.total S)).filter (fun r => PP.Same S (PP.sets r.2)) =
        Finset.univ.image u

def PPCountStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S : Fin k → Finset (Torus d L)),
    (∃ u : Equiv.Perm (Fin k) → PP.Order B, Function.Injective u ∧
      (PP.orders B (PP.total S)).filter (fun r => PP.Same S (PP.sets r.2)) =
        Finset.univ.image u) → PP.sumRule B S

def PPReorderStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B last : Finset (Torus d L))
    (k j : ℕ) (S : Fin k → Finset (Torus d L)) (D : Fin j → Finset (Torus d L)),
    PP.Same S D → j = k ∧ PP.blockTerm p i B last D = PP.blockTerm p i B last S

def PPOrdersStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S T : Fin k → Finset (Torus d L)), Blocks B S T →
    k ≤ B.card ∧ (∑ x, PP.index B (PP.total S) x) ≤ B.card ∧ PP.sumRule B S ∧
    ∀ (p : Parameters) (i : System) (last : Finset (Torus d L)) (e : Env d L),
      (∀ A, numerator p i B (PP.test B last) e A =
        if A = ∅ then PP.avg (PP.G p i B e) last else 0) →
      coeff p i B (PP.test B last) (PP.index B (PP.total S)) e =
        ∑ r ∈ PP.orders B (PP.total S), (-1:ℝ)^r.1 * PP.blockTerm p i B last (PP.sets r.2) e

end Parisi
