module
public import Parisi.PinProducts.Statements.Base

@[expose] public section
noncomputable section
open scoped Classical
namespace Parisi
open Spatial

namespace PP.E

variable {d : Dim} {L : Side} {k j : ℕ}

def Link (c : Features (Torus d L)) (x y : Torus d L) : Prop :=
  torusDist x y = 1 ∧ ∃ e : Edge (Torus d L), c = .inr e ∧ e.val = s(x, y)

def Inner (U : Finset (Torus d L)) (c : Features (Torus d L)) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, Link c x y

def Together (S : Fin k → Finset (Torus d L)) (x y : Torus d L) : Prop :=
  ∃ i, x ∈ S i ∧ y ∈ S i

def Agree (S : Fin k → Finset (Torus d L)) (D : Fin j → Finset (Torus d L)) : Prop :=
  ∀ x ∈ total S, ∀ y ∈ total S, torusDist x y = 1 → (Together S x y ↔ Together D x y)

abbrev Request (T : Fin k → Finset (Torus d L)) := Σ i, ↥(T i)

def Assignment (S T : Fin k → Finset (Torus d L))
    (m : Request T → Features (Torus d L)) : Prop :=
  ∀ a, ∃ x ∈ S a.1, Link (m a) x a.2.val

def selector (S T : Fin k → Finset (Torus d L))
    (m : Request T → Features (Torus d L)) (c : Features (Torus d L)) : Tag :=
  if Inner (total S) c then
    if ∃ i, Inner (S i) c then .stay else .split
  else if c ∈ Finset.univ.image m then .mark else .idle

def boundaryFactor (p : Parameters) (U : Finset (Torus d L))
    (c : Features (Torus d L)) : ℝ :=
  if c ∈ incident U ∧ ¬ Inner U c then Real.exp (2 * v p d) else 1

end PP.E

open PP.E

def PPEIncidentStatement : Prop :=
  ∀ (d : Dim) (L : Side),
    (∀ x y : Torus d L, torusDist x y = 1 → ∃ c, Link c x y) ∧
    ∀ (U : Finset (Torus d L)) (c : Features (Torus d L)),
      c ∈ incident U ↔ ∃ x ∈ U, ∃ y, Link c x y

def PPEEndpointsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (c : Features (Torus d L)) (x y : Torus d L), Link c x y →
    (∀ U, Inner U c ↔ x ∈ U ∧ y ∈ U) ∧
    ∀ σ : Spin (Torus d L), feature σ c = sign (σ x) * sign (σ y)

def PPEInnerCardStatement : Prop :=
  ∀ (d : Dim) (L : Side) (U : Finset (Torus d L)),
    (Finset.univ.filter (Inner U)).card ≤ U.card ^ 2

def PPEMarksStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S T : Fin k → Finset (Torus d L)), Blocks B S T →
    (∀ x y : Torus d L, torusDist x y = 1 → ∃ c, Link c x y) →
    ∃ m : Request T → Features (Torus d L), Assignment S T m ∧ Function.Injective m

def PPECountStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S T : Fin k → Finset (Torus d L)) (m : Request T → Features (Torus d L)),
    PP.total S ⊆ B →
    (Finset.univ.filter (Inner (PP.total S))).card ≤ (PP.total S).card ^ 2 →
    PP.cost (selector S T m) ≤ B.card ^ 2 + ∑ i, (T i).card

def PPESupportStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S T : Fin k → Finset (Torus d L)) (m : Request T → Features (Torus d L)),
    PP.total S ⊆ B → Assignment S T m →
    (∀ c, c ∉ incident B → selector S T m c = .idle) ∧
    PP.cost (selector S T m) ≤ B.card ^ 2 + ∑ i, (T i).card

def PPENoSplitStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S T : Fin k → Finset (Torus d L)), Blocks B S T →
    ∀ (j : ℕ) (D : Fin j → Finset (Torus d L)), PP.Cover (PP.total S) D →
    Agree S D → ∀ i, ∃ l, S i ⊆ D l

def PPENoMergeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S T : Fin k → Finset (Torus d L)), Blocks B S T →
    ∀ (j : ℕ) (D : Fin j → Finset (Torus d L)), PP.Cover (PP.total S) D →
    Agree S D → (∀ i, ∃ l, S i ⊆ D l) → PP.Same S D

def PPEInsideSlopeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (j : ℕ)
    (D : Fin j → Finset (Torus d L)) (σ : Fin j → Spin (Torus d L))
    (c : Features (Torus d L)) (x y : Torus d L),
    PP.Cover (PP.total D) D → PP.total D ⊆ B → x ∈ PP.total D → y ∈ PP.total D →
    c ∈ incident B → (∀ τ : Spin (Torus d L), feature τ c = sign (τ x) * sign (τ y)) →
    PP.slope B D σ c = if Together D x y then 0 else -4

def PPEBoundarySlopeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S : Fin k → Finset (Torus d L)) (σ : Fin k → Spin (Torus d L))
    (c : Features (Torus d L)) (x y : Torus d L) (i : Fin k),
    PP.Cover (PP.total S) S → PP.total S ⊆ B → x ∈ S i → y ∉ PP.total S →
    c ∈ incident B → (∀ τ : Spin (Torus d L), feature τ c = sign (τ x) * sign (τ y)) →
    PP.slope B S σ c = -2 * sign (PP.force B ∅ (σ i) y)

def PPEAwaySlopeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S : Fin k → Finset (Torus d L)) (σ : Fin k → Spin (Torus d L))
    (c : Features (Torus d L)), c ∉ incident (PP.total S) → PP.slope B S σ c = 0

def PPEResponsesStatement : Prop :=
  ∀ (p : Parameters) (d : Dim),
    PP.response p d .stay 0 = 1 ∧ PP.response p d .stay (-4) = 0 ∧
    PP.response p d .split 0 = 0 ∧ PP.response p d .split (-4) = 1 ∧
    PP.response p d .idle 0 = 1 ∧
    ∀ s : Bool, PP.response p d .idle (-2 * sign s) = Real.exp (2 * PP.v p d) ∧
      PP.response p d .mark (-2 * sign s) = Real.exp (2 * PP.v p d) * sign s

def PPEInsideStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S T : Fin k → Finset (Torus d L)) (m : Request T → Features (Torus d L)),
    PP.total S ⊆ B → ∀ (j : ℕ) (D : Fin j → Finset (Torus d L)),
    PP.Cover (PP.total S) D → ∀ (σ : Fin j → Spin (Torus d L))
      (c : Features (Torus d L)) (x y : Torus d L),
    Link c x y → x ∈ PP.total S → y ∈ PP.total S →
    PP.response p d (selector S T m c) (PP.slope B D σ c) =
      if Together S x y ↔ Together D x y then 1 else 0

def PPEKillStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S T : Fin k → Finset (Torus d L)) (m : Request T → Features (Torus d L)),
    Blocks B S T → PP.total S ⊆ B →
    ∀ (j : ℕ) (D : Fin j → Finset (Torus d L)), PP.Cover (PP.total S) D → ¬ PP.Same S D →
    ∀ σ : Fin j → Spin (Torus d L),
      (∏ c, PP.response p d (selector S T m c) (PP.slope B D σ c)) = 0

def PPEUnmarkedStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S T : Fin k → Finset (Torus d L)) (m : Request T → Features (Torus d L)),
    PP.Cover (PP.total S) S → PP.total S ⊆ B →
    ∀ (σ : Fin k → Spin (Torus d L)) (c : Features (Torus d L)), c ∉ Finset.univ.image m →
    PP.response p d (selector S T m c) (PP.slope B S σ c) = boundaryFactor p (PP.total S) c

def PPEMarkedStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S T : Fin k → Finset (Torus d L)) (m : Request T → Features (Torus d L)),
    Blocks B S T → PP.Cover (PP.total S) S → PP.total S ⊆ B → Assignment S T m →
    ∀ (σ : Fin k → Spin (Torus d L)) (a : Request T),
    PP.response p d (selector S T m (m a)) (PP.slope B S σ (m a)) =
      boundaryFactor p (PP.total S) (m a) * sign (σ a.1 a.2.val)

def PPEExtractStatement : Prop :=
  ∀ (d : Dim) (L : Side) (k : ℕ) (T : Fin k → Finset (Torus d L))
    (m : Request T → Features (Torus d L)) (σ : Fin k → Spin (Torus d L))
    (f g : Features (Torus d L) → ℝ), Function.Injective m →
    (∀ c, c ∉ Finset.univ.image m → f c = g c) →
    (∀ a, f (m a) = g (m a) * sign (σ a.1 a.2.val)) →
    (∏ c, f c) = (∏ c, g c) * ∏ i, character (T i) (σ i)

def PPEPrescribedStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (k : ℕ)
    (S T : Fin k → Finset (Torus d L)) (m : Request T → Features (Torus d L)),
    Blocks B S T → PP.total S ⊆ B → Assignment S T m → Function.Injective m →
    ∃ R : ℝ, 1 ≤ R ∧ ∀ σ : Fin k → Spin (Torus d L),
      (∏ c, PP.response p d (selector S T m c) (PP.slope B S σ c)) =
        R * ∏ l, character (T l) (σ l)

def PPESelectStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (k : ℕ) (S T : Fin k → Finset (Torus d L)), Blocks B S T →
    ∃ (w : Features (Torus d L) → PP.Tag) (R : ℝ),
      (∀ c, c ∉ incident B → w c = .idle) ∧
      PP.cost w ≤ B.card ^ 2 + ∑ j, (T j).card ∧ 1 ≤ R ∧
      (∀ (j : ℕ) (D : Fin j → Finset (Torus d L)),
        PP.Cover (PP.total S) D → ¬ PP.Same S D →
        ∀ σ : Fin j → Spin (Torus d L),
          (∏ c, PP.response p d (w c) (PP.slope B D σ c)) = 0) ∧
      ∀ σ : Fin k → Spin (Torus d L),
        (∏ c, PP.response p d (w c) (PP.slope B S σ c)) =
          R * ∏ l, character (T l) (σ l)

end Parisi
