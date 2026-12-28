module
public import Parisi.Coherence.Statements.Law

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

def CoherencePrefixStatement : Prop :=
  ∀ (d : Dim) (L : Side) (s x : Torus d L) (i j : ℕ),
    First (max i j + 1) (fun σ => raw s i j σ x ^ 2)

def CoherenceWindowStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x z : Torus d L) (i j : ℕ),
    (∀ y (σ : Config d L), weighted (torusK d L y) σ i j =
      (window (neighbors y) σ i j).val) →
    (fun σ => ((window (neighbors x) σ i j).val - (window (neighbors z) σ i j).val)^2) =
      (fun σ => raw (z-x) i j σ x ^ 2)

def CoherenceShiftStatement : Prop :=
  ∀ (d : Dim) (L : Side),
    (∀ x y t : Torus d L, torusDist (x+t) (y+t) = torusDist x y) →
    ∀ (s x t : Torus d L) (i j : ℕ) (σ : Config d L),
      raw s i j (fun k => σ k ∘ Equiv.addRight t) x = raw s i j σ (x+t)

def CoherenceAtSiteStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (x z : Torus d L) (i j : ℕ),
    let F : Test d L := fun σ =>
      ((window (neighbors x) σ i j).val - (window (neighbors z) σ i j).val)^2
    CoherenceIntegrals p F ∧
      average (finite p d L) F = expect p .original ∅ (fun σ => raw (z-x) i j σ x ^ 2)

def CoherenceStationaryStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (s : Torus d L) (i j : ℕ) (x y : Torus d L),
    expect p .original ∅ (fun σ => raw s i j σ x ^ 2) =
      expect p .original ∅ (fun σ => raw s i j σ y ^ 2)

def CoherenceMeanStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (s x : Torus d L) (i j : ℕ),
    expect p .original ∅ (fun σ => raw s i j σ x ^ 2) =
      normSq p .original (raw s i j)

def CoherenceTransportStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (x z : Torus d L) (i j : ℕ),
    average (finite p d L) (fun σ =>
      ((window (neighbors x) σ i j).val - (window (neighbors z) σ i j).val)^2) =
    normSq p .original (raw (z-x) i j)

end Parisi
