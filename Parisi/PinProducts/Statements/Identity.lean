module
public import Parisi.PinProducts.Statements.Integration

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial

namespace PP
variable {d : Dim} {L : Side} {k : ℕ}

def target (p : Parameters) (i : System) (B last : Finset (Torus d L))
    (w : Features (Torus d L) → Tag) (S : Fin k → Finset (Torus d L)) (e : Env d L) : ℝ :=
  likelihood p B e.1 * weight p d w e.1 * coeff p i B (test B last) (index B (total S)) e

def isolates (p : Parameters) (B : Finset (Torus d L)) (w : Features (Torus d L) → Tag)
    (S T : Fin k → Finset (Torus d L)) (R : ℝ) : Prop :=
  (∀ (j : ℕ) (D : Fin j → Finset (Torus d L)),
    Cover (total S) D → ¬ Same S D → ∀ σ, answers p B w D σ = 0) ∧
    ∀ σ, answers p B w S σ = R * ∏ l, character (T l) (σ l)

end PP

def PPSelectedTermStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B last : Finset (Torus d L))
    (w : Features (Torus d L) → PP.Tag) (k : ℕ) (S T : Fin k → Finset (Torus d L)) (R : ℝ),
    Blocks B S T → likelihoodFacts p B → Measurable (PP.weight p d w) →
    (∀ c, c ∉ incident B → w c = .idle) → PP.Transform p d w → PP.isolates p B w S T R →
    ∀ (j : ℕ) (D : Fin j → Finset (Torus d L)), PP.Cover (PP.total S) D →
    (∀ l, D l ⊆ B) →
    PP.Eval (ambient d L) (fun e => (-1:ℝ)^j * PP.changed p i B last w D e)
      (if PP.Same S D then (-1:ℝ)^k * (R * samples p i B B (fun _ => PP.chars T last)) else 0)

def PPFoldStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B last : Finset (Torus d L))
    (w : Features (Torus d L) → PP.Tag) (k : ℕ) (S : Fin k → Finset (Torus d L)) (a : ℝ),
    PP.sumRule B S →
    (∀ e, coeff p i B (PP.test B last) (PP.index B (PP.total S)) e =
      ∑ r ∈ PP.orders B (PP.total S), (-1:ℝ)^r.1 * PP.blockTerm p i B last (PP.sets r.2) e) →
    (∀ (j : ℕ) (D : Fin j → Finset (Torus d L)), PP.Cover (PP.total S) D →
      (∀ l, D l ⊆ B) →
      PP.Eval (ambient d L) (fun e => (-1:ℝ)^j * PP.changed p i B last w D e)
        (if PP.Same S D then (-1:ℝ)^k * a else 0)) →
    PP.Eval (ambient d L) (PP.target p i B last w S) ((-1:ℝ)^k * (k.factorial : ℝ) * a)

def PPIdentityStatement : Prop :=
  ∀ p : Parameters, ∃ K : ℝ, 0 < K ∧ ∀ d : Dim, 1 ≤ Real.log d.val →
    ∀ (L : Side) (B : Finset (Torus d L)) (k : ℕ)
      (S T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L)),
      Blocks B S T → ∃ (w : Features (Torus d L) → PP.Tag) (R : ℝ),
        1 ≤ R ∧ PP.cost w ≤ B.card ^ 2 + ∑ j, (T j).card ∧
        incidentWeight B (PP.weight p d w) ∧
        Integrable (fun z => PP.weight p d w z ^ 4) (iid (Features (Torus d L))).toMeasure ∧
        Real.rpow (∫ z, PP.weight p d w z ^ 4 ∂(iid (Features (Torus d L))).toMeasure) (1/4:ℝ)
          ≤ Real.exp (K * (PP.cost w : ℝ) * Real.log d.val) ∧
        ∀ i : System,
          let f := fun e : Env d L => likelihood p B e.1 * PP.weight p d w e.1 *
            coeff p i B (PP.test B last) (PP.index B (PP.total S)) e
          Integrable f (ambient d L) ∧
          (∫ e, f e ∂ambient d L) = (-1:ℝ)^k * (k.factorial : ℝ) * R *
            samples p i B B (fun _ => PP.chars T last)

end Parisi
