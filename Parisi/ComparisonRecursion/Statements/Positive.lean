module
public import Parisi.ComparisonRecursion.Statements.Scale

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

def CRPairStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (c A : ℕ) (K : ℝ), CRData p d L c A K →
    ∀ (B : Finset (Torus d L)) (m n v R : ℕ), nearPins B →
    extended d (crWide A c) m B.card n v R → 0 ≤ eta d →
    ∀ (F : Form d L) (e : Emission d L) (r : Torus d L),
      F.Small n R → e.OK r m n v R → F.width + chainWidth e.chain ≤ v →
      ∀ i, |pinnedPair p i B F e.chain e.shift.field| ≤
        budget d K m * w d (len e.chain) * g p d L i + crH d K m

def CRMomentStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (c A : ℕ) (K : ℝ), CRData p d L c A K →
    ∀ (m n v R : ℕ), CRNumbers p d K m n v R → ∀ i,
      hMoment p d L i m ≤ budget d K m * crH d K m ∧
      ∀ s : Torus d L, s ≠ 0 → radius s ≤ R+1 →
        rowMoment p i m s ≤ budget d K m ^ 2 * Real.rpow d.val (-(m:ℝ))

def CRPadStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Form d L) (n R c m : ℕ), F.Small n R →
    F.Small (enlarge c m n) (growRadius c m R)

def CRListStatement : Prop :=
  ∀ (X : Type) (l : List (ℝ × X)) (f : X → ℝ) (U Y : ℝ), 0 ≤ Y → mass l ≤ U →
    (∀ a ∈ l, |f a.2| ≤ Y) → |evalList l f| ≤ U * Y

def CRSubtractStatement : Prop :=
  ∀ (J S T : System → ℝ) (d U Z H g₀ g₁ e : ℝ),
    0 < d → 16 ≤ U → 0 ≤ Z → 0 ≤ H → 0 ≤ g₀ → 0 ≤ g₁ → 0 ≤ e →
    (∀ i, |J i - (S i + T i / d)| ≤ U^2 * H) →
    |S .original| ≤ U * (U * e * g₀ + H) →
    |S .auxiliary| ≤ U * (U * e * g₁ + H) →
    |T .original - T .auxiliary| ≤ U * Z →
    |J .original - J .auxiliary| ≤ U^3 * (e * (g₀+g₁) + H + Z/d)

def CRIterationErrorStatement : Prop :=
  ∀ (d : Dim) (m : ℕ) (K D h : ℝ), D ≤ K → 0 ≤ eta d → eta d ≤ 1 →
    h ≤ budget d K m * crH d K m →
    budget d D m ≤ budget d K m ∧
    budget d D m * eta d * h ≤ budget d K m ^ 2 * crH d K m

def CRPositiveStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (c A : ℕ) (K : ℝ), CRData p d L c A K →
    ∀ (B : Finset (Torus d L)) (N : Node d L) (F : Form d L) (r : Torus d L)
      (m n v R : ℕ), pinInput B N F r (A+1) m n v R →
      |N.pin p .original B F - N.pin p .auxiliary B F| ≤
        budget d K m ^ 3 * crCharge p B c K (eta d) m n v R

def CRAdvertiseStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (c : ℕ) (K : ℝ) (m n v R : ℕ) (a : ℝ), CRBase p d L →
    CRNumbers p d K m n v R →
    a ≤ budget d K m ^ 3 * crCharge p B c K (eta d) m n v R →
    a ≤ budget d K m ^ 10 * crCharge p B (c+1) K (eta d) m n v R

def CRRaiseStatement : Prop := CRFitStatement → CRAdvertiseStatement

end Parisi
