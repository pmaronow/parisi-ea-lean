module
public import Parisi.PinnedPairing.Statements.Reduction

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Filter

def ppLarge (A : ℕ) (C : ℝ) : ℕ := 3*A + ⌈C⌉₊
def ppExponent (A : ℕ) (C H : ℝ) : ℝ := C * (A+3) + A + 6 + 2*H
def ppPoly (P m k : ℕ) : ℝ := ((k:ℝ) + P * m^8)^(P*m^3)
def ppFloor (d : Dim) (m : ℕ) : ℝ := Real.rpow d.val (-(m:ℝ))
def ppBase (p : Parameters) (i : System) (d : Dim) (L : Side) (m j : ℕ) : ℝ :=
  w d j * g p d L i + ppFloor d m

def ppRangeStatement : Prop :=
  ∀ (A : ℕ), 1 ≤ A → ∀ᶠ d : Dim in atTop, ∀ m b n v R : ℕ,
    extended d A m b n v R → momentRange d m ∧
      ((v+b:ℕ):ℝ) ≤ Real.rpow d.val (1/8:ℝ)

def ppRankStatement : Prop :=
  ∀ᶠ d : Dim in atTop, ∀ (L : Side) (m : ℕ), SpectrumFacts d L → momentRange d m →
    Real.sqrt (rho d L) ≤ ppFloor d m

def ppUniformStatement : Prop :=
  ∀ (A : ℕ), 1 ≤ A → ∀ᶠ d : Dim in atTop, ∀ (L : Side) (m b n v R : ℕ),
    SpectrumFacts d L → extended d A m b n v R → momentRange d m ∧
    ((v+b:ℕ):ℝ) ≤ Real.rpow d.val (1/8:ℝ) ∧ Real.sqrt (rho d L) ≤ ppFloor d m

def ppEnlargeStatement : Prop :=
  ∀ (d : Dim) (A m b n v R : ℕ) (C : ℝ), extended d A m b n v R →
    extended d A m b 2 v R ∧ 1 ≤ ppLarge A C ∧ regime d (ppLarge A C) m b n

def ppRadiusCostStatement : Prop :=
  ∀ (A m R : ℕ), 4 ≤ m → Real.log (2 + (R:ℝ)) ≤ (A:ℝ)*m^3 →
    1 + ((4*R+3:ℕ):ℝ) ≤ Real.exp (((A:ℝ)+2)*m^3)

def ppSlotCostStatement : Prop :=
  ∀ (d : Dim) (A m b n v R k : ℕ) (C : ℝ), extended d A m b n v R →
    (((n+k:ℕ):ℝ) + (v+b:ℕ)) ≤ (k:ℝ) + ppLarge A C * m^8 ∧
    1 ≤ ppPoly (ppLarge A C) m k

def ppXiCostStatement : Prop :=
  ∀ (A m b n v R k : ℕ) (C : ℝ), 0 < C → 4 ≤ m →
    1 + ((4*R+3:ℕ):ℝ) ≤ Real.exp (((A:ℝ)+2)*m^3) →
    (((n+k:ℕ):ℝ) + (v+b:ℕ)) ≤ (k:ℝ) + ppLarge A C * m^8 →
    1 ≤ n → 1 ≤ v →
    Real.rpow (Xi m (n+k) (v+b) (4*R+3)) C ≤
      Real.exp (C*((A:ℝ)+3)*m^4) * ppPoly (ppLarge A C) m k

def ppLengthStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L), Real.sqrt (lengthSq s) ≤ radius s

def ppWeightsStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L →
    ∀ j, 0 ≤ w d j ∧ w d j ≤ 1 ∧ 0 ≤ wRow d j ∧ wRow d j ≤ 1

def ppSignsStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (m : ℕ),
    0 ≤ g p d L i ∧ 0 ≤ hMoment p d L i m ∧ 0 < ppFloor d m

def ppMomentSquareStatement : Prop :=
  ∀ (d : Dim) (m : ℕ) (H h : ℝ), 0 ≤ h →
    h ≤ Real.exp (H*(m:ℝ)^5) * Real.rpow d.val (-(m:ℝ)/2) →
    h^2 ≤ Real.exp (2*H*(m:ℝ)^5) * ppFloor d m

def ppBracketStatement : Prop :=
  ∀ (f g₀ h a b o z l T Q : ℝ), 0 ≤ f → 0 ≤ g₀ → 0 ≤ h →
    0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 1 ≤ T → 1 ≤ Q →
    o ≤ 8*f → z ≤ l * Real.sqrt g₀ → l ≤ T → h^2 ≤ Q*f →
    b*o + a*(Real.sqrt g₀+h)*z ≤ 11 * T * Q * (a*g₀+f)

def ppErrorStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (S : Shift d L)
    (r : Torus d L) (A m n R j : ℕ) (H : ℝ), 0 < H → SpectrumFacts d L →
    moments p H d L → highFacts p i d L → momentRange d m →
    Real.sqrt (rho d L) ≤ ppFloor d m → S.OK r n (4*R+3) →
    1 + ((4*R+3:ℕ):ℝ) ≤ Real.exp (((A:ℝ)+2)*m^3) →
    weightedError p i S.field j m ≤
      11 * Real.exp (((A:ℝ)+2)*m^3) * Real.exp (2*H*(m:ℝ)^5) * ppBase p i d L m j

def ppCombineStatement : Prop :=
  ∀ (A m : ℕ) (C H X P x y t : ℝ), 4 ≤ m → 0 < C → 0 ≤ X → 1 ≤ P → 0 ≤ x →
    x ≤ Real.exp (C*((A:ℝ)+3)*m^4) * P →
    y ≤ 11 * Real.exp (((A:ℝ)+2)*m^3) * Real.exp (2*H*(m:ℝ)^5) * X →
    t ≤ 2 * (x*y) → t ≤ Real.exp (ppExponent A C H * (m:ℝ)^5) * P * X

def ppFirstBoundStatement : Prop :=
  ∀ {d : Dim} {L : Side} (p : Parameters) (i : System) (B : Finset (Torus d L))
    (m n v R j A : ℕ) (C H : ℝ) (U : Test d L),
    0 < C → 0 < H → ppGeometry d L → SpectrumFacts d L → moments p H d L →
    highFacts p i d L → iterTest p C d L → extended d A m B.card n v R →
    momentRange d m → ((v+B.card:ℕ):ℝ) ≤ Real.rpow d.val (1/8:ℝ) →
    Real.sqrt (rho d L) ≤ ppFloor d m → ppPresentation p i B m n v R j U →
    ∀ k, |ppTerm p i B n U k| ≤ Real.exp (ppExponent A C H * (m:ℝ)^5) *
      ppPoly (ppLarge A C) m k * ppBase p i d L m j

end Parisi
