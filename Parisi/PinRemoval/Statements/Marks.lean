module
public import Parisi.PinRemoval.Statements.Finite
public import Parisi.Spatial.Transfer

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial Cascade Local Contracts

namespace PinRemoval
abbrev Node (d : Dim) := Σ i : Fin (depth d), Branches (i.val + 1)
abbrev TreeMarks (d : Dim) (L : Side) := Marks (depth d) (Vec d L)
abbrev Pair (d : Dim) (L : Side) (S : Finset (Leaves d)) := Spin (Torus d L) × ↥S

def marks (d : Dim) (L : Side) : Law (TreeMarks d L) :=
  markLaw (fun _ => iid (Torus d L))

variable {d : Dim} {L : Side}

def nodes (S : Finset (Leaves d)) : Finset (Node d) :=
  S.biUnion fun a => Finset.univ.image fun i => Sigma.mk i (child a i)

abbrev Col (d : Dim) (L : Side) (S : Finset (Leaves d)) := ↥(nodes S) × Torus d L

def flat (m : TreeMarks d L) (q : Node d) : Vec d L := m q.1 q.2

def project (S : Finset (Leaves d)) (m : TreeMarks d L) (j : Col d L S) : ℝ :=
  flat m j.1.val j.2

def visits (S : Finset (Leaves d)) : Prop :=
  ∀ (a : ↥S) (g : Node d → ℝ),
    (∑ q : ↥(nodes S), if q.val.2 = child a.val q.val.1 then g q.val else 0) =
    ∑ i, g ⟨i, child a.val i⟩

def coeffs (S : Finset (Leaves d)) (u : Pair d L S) (j : Col d L S) : ℝ :=
  if j.1.val.2 = child u.2.val j.1.val.1 then Real.sqrt (delta d) * sign (u.1 j.2) else 0

def variances (S : Finset (Leaves d)) (B : Finset (Torus d L)) (j : Col d L S) : ℝ :=
  if j.2 ∈ B then 0 else 1

def masked (S : Finset (Leaves d)) (B : Finset (Torus d L)) (m : TreeMarks d L)
    (j : Col d L S) : ℝ := variances S B j * project S m j

def gain (B : Finset (Torus d L)) (m : TreeMarks d L) (a : Leaves d)
    (σ : Spin (Torus d L)) : ℝ :=
  twist (amp d L .auxiliary B) (pathAt (pathMarks a m) (depth d)) σ

def pairing (S : Finset (Leaves d)) (B : Finset (Torus d L)) (u v : Pair d L S) : ℝ :=
  ∑ i, if child u.2.val i = child v.2.val i then
    delta d * (∑ x ∈ B, sign (u.1 x) * sign (v.1 x)) else 0

def tilted (S : Finset (Leaves d)) (B : Finset (Torus d L)) (q : Pair d L S → ℝ)
    (m : TreeMarks d L) (u : Pair d L S) : ℝ := q u * Real.exp (gain B m u.2.val u.1)

def pairMean (S : Finset (Leaves d)) (B : Finset (Torus d L)) (q : Pair d L S → ℝ)
    {n : ℕ} (f : (Fin n → Pair d L S) → ℝ) : ℝ :=
  ∫ m, testSum (normed (tilted S B q m)) f ∂(marks d L).toMeasure

end PinRemoval
open PinRemoval

def pinRemovalFlattenStatement : Prop :=
  ∀ (d : Dim) (L : Side), Measurable (flat (d := d) (L := L)) ∧
    (marks d L).toMeasure.map flat =
      Measure.infinitePi (fun _ : Node d => (iid (Torus d L)).toMeasure)

def pinRemovalRestrictStatement : Prop :=
  ∀ (A V : Type) (s : Finset A),
    let g := fun (z : A → V → ℝ) (j : ↥s × V) => z j.1.val j.2
    Measurable g ∧
    (Measure.infinitePi (fun _ : A => (iid V).toMeasure)).map g =
      (iid (↥s × V)).toMeasure

def pinRemovalProjectionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (S : Finset (Leaves d)),
    Measurable (project (L := L) S) ∧
    (marks d L).toMeasure.map (project S) = (iid (Col d L S)).toMeasure

def pinRemovalVisitStatement : Prop :=
  ∀ (d : Dim) (S : Finset (Leaves d)), visits S

def pinRemovalEnergyStatement : Prop :=
  ∀ (d : Dim) (L : Side) (S : Finset (Leaves d)), visits S →
    ∀ (B : Finset (Torus d L)) (m : TreeMarks d L) (u : Pair d L S),
      lin (coeffs S u) (masked S B m) = gain B m u.2.val u.1

def pinRemovalPairingStatement : Prop :=
  ∀ (d : Dim) (L : Side) (S : Finset (Leaves d)), visits S → 0 < delta d →
    ∀ (B : Finset (Torus d L)) (u v : Pair d L S),
      gram (variances S ∅ - variances S B) (coeffs S) u v = pairing S B u v

def pinRemovalBudgetStatement : Prop :=
  ∀ (d : Dim) (L : Side) (S : Finset (Leaves d)), 0 < delta d →
    (depth d : ℝ) * delta d < kappa d →
    ∀ (B : Finset (Torus d L)) (u v : Pair d L S),
      |pairing S B u v| ≤ B.card * kappa d

def pinRemovalGramStatement : Prop :=
  ∀ (d : Dim) (L : Side) (S : Finset (Leaves d)), 0 < delta d →
    (depth d : ℝ) * delta d < kappa d →
    ∀ (B : Finset (Torus d L)) (u v : Pair d L S),
      |gram (variances S ∅ - variances S B) (coeffs S) u v| ≤ B.card * kappa d

def pinRemovalEndpointsStatement : Prop :=
  ∀ (I Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (π : Ω → I → ℝ)
    (v w : I → ℝ) (H : (I → ℝ) → ℝ),
    Measurable π → μ.map π = (iid I).toMeasure → Measurable H →
    (∃ M : ℝ, ∀ x, |H x| ≤ M) →
    (∀ i, v i = 0 ∨ v i = 1) → (∀ i, w i = 0 ∨ w i = 1) →
    heatMean v w H 0 = (∫ m, H (fun i => v i * π m i) ∂μ) ∧
    heatMean v w H 1 = (∫ m, H (fun i => w i * π m i) ∂μ)

def pinRemovalMeansStatement : Prop :=
  ∀ (d : Dim) (L : Side) (S : Finset (Leaves d)) (q : Pair d L S → ℝ)
    (n : ℕ) (f : (Fin n → Pair d L S) → ℝ) (B : Finset (Torus d L)),
    Good q → (∃ M : ℝ, ∀ t, |f t| ≤ M) →
    let H := response q (coeffs S) f
    let h := heatMean (variances S B) (variances S ∅) H
    h 0 = pairMean S B q f ∧ h 1 = pairMean S ∅ q f

def pinRemovalMarksStatement : Prop :=
  HeatStatement → ∀ (d : Dim) (L : Side) (S : Finset (Leaves d)) (q : Pair d L S → ℝ)
    (n : ℕ) (f : (Fin n → Pair d L S) → ℝ) (B : Finset (Torus d L)) (M : ℝ),
    0 < delta d → (depth d : ℝ) * delta d < kappa d →
    Good q → 1 ≤ n → 0 ≤ M → (∀ t, |f t| ≤ M) →
    |pairMean S ∅ q f - pairMean S B q f| ≤ 3 * (n : ℝ)^2 * B.card * kappa d * M

end Parisi
