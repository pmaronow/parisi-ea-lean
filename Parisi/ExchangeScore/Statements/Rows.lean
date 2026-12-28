module
public import Parisi.Spatial.Model

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def xsVar (p : Parameters) (K : Mat d L) : Noise (Torus d L) :=
  Sum.elim (fun _ => p.γ) (fun e => p.t * edgeEntry K e)

def xsSlope (p : Parameters) (x s : Torus d L) (j : Features (Torus d L)) : ℝ :=
  xsVar p (swappedProfile x s 1) j - xsVar p (torusK d L) j

def xsExterior (x y : Torus d L) : Finset (Torus d L) :=
  (Finset.univ.erase x).erase y

def xsDiff (x y z : Torus d L) : ℝ := torusK d L x z - torusK d L y z

def xsHit (x z : Torus d L) (e : Edge (Torus d L)) : ℝ :=
  if e.val = Sym2.mk x z then 1 else 0

def xsStar (x y : Torus d L) (e : Edge (Torus d L)) : ℝ :=
  ∑ z ∈ xsExterior x y, xsDiff x y z * (xsHit y z e - xsHit x z e)

def xsOutsideRow (x s : Torus d L) (σ : Config d L) (a b : ℕ) : ℝ :=
  ∑ z ∈ xsExterior x (x+s), xsDiff x (x+s) z * u σ a b z

def xsRowId (x s : Torus d L) : Prop :=
  ∀ (σ : Config d L) (a b : ℕ), row s a b σ x = xsOutsideRow x s σ a b

def xsContract (p : Parameters) (x s : Torus d L) : Prop :=
  ∀ (σ : Config d L) (a b : ℕ),
    (∑ j, xsSlope p x s j * (feature (σ a) j * feature (σ b) j)) =
      p.t * pairScore x s σ a b

def XsRowStatement : Prop :=
  ∀ (d : Dim) (L : Side), ValidProfile (torusK d L) →
    ∀ x s : Torus d L, s ≠ 0 → xsRowId x s

def XsStarStatement : Prop :=
  ∀ (d : Dim) (L : Side), ValidProfile (torusK d L) →
    ∀ (p : Parameters) (x s : Torus d L), s ≠ 0 → ∀ e : Edge (Torus d L),
      xsSlope p x s (.inr e) = p.t * xsStar x (x+s) e

def XsHitStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x z : Torus d L), x ≠ z →
    ∀ (σ : Config d L) (a b : ℕ),
      (∑ e, xsHit x z e * (edgeSign (σ a) e * edgeSign (σ b) e)) =
        u σ a b x * u σ a b z

def XsCollectStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (x s : Torus d L),
    xsRowId x s →
    (∀ e : Edge (Torus d L), xsSlope p x s (.inr e) = p.t * xsStar x (x+s) e) →
    (∀ y z : Torus d L, y ≠ z → ∀ (σ : Config d L) (a b : ℕ),
      (∑ e, xsHit y z e * (edgeSign (σ a) e * edgeSign (σ b) e)) =
        u σ a b y * u σ a b z) →
    xsContract p x s

def XsCovarianceStatement : Prop :=
  ∀ (d : Dim) (L : Side), ValidProfile (torusK d L) →
    ∀ (p : Parameters) (x s : Torus d L), s ≠ 0 → xsContract p x s

def XsPairBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side), ValidProfile (torusK d L) →
    (∀ x, (∑ z, torusK d L x z) = 1) →
    ∀ x s : Torus d L, xsRowId x s →
      ∀ (σ : Config d L) (a b : ℕ), |pairScore x s σ a b| ≤ 4

def xsPairs (n : ℕ) (P : ℕ → ℕ → ℝ) : ℝ :=
  (∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, P a b)
    - n * (∑ a ∈ Finset.range n, P a n) + ((n + 1).choose 2 : ℝ) * P n (n+1)

def XsCountsStatement : Prop :=
  ∀ n : ℕ, (∑ b ∈ Finset.range n, (b : ℝ)) + (n : ℝ)^2 +
    ((n+1).choose 2 : ℝ) = 2 * (n : ℝ)^2 ∧
    2 * ((n+1).choose 2 : ℝ) = (n : ℝ) * (n+1)

def XsTriangleStatement : Prop :=
  ∀ (n : ℕ) (P : ℕ → ℕ → ℝ), (∀ a b, |P a b| ≤ 4) →
    (∑ b ∈ Finset.range n, (b : ℝ)) + (n : ℝ)^2 +
      ((n+1).choose 2 : ℝ) = 2 * (n : ℝ)^2 →
    |xsPairs n P| ≤ 8 * (n : ℝ)^2

def xsSmall (x s : Torus d L) : Prop :=
  ∀ (n : ℕ) (σ : Config d L), |score n x s σ| ≤ 8 * (n : ℝ)^2

def XsScoreBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side), ValidProfile (torusK d L) →
    (∀ x, (∑ z, torusK d L x z) = 1) →
    ∀ x s : Torus d L, s ≠ 0 → xsSmall x s

def XsScoreSlotsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (n : ℕ) (U : Test d L), First n U →
    First (n+2) (fun σ => U σ * score n x s σ)

end Parisi
