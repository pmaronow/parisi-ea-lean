module
public import Parisi.SwapRemainder.Statements.Base

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

def sRSeriesTerm (c : ℝ) (b J m n k : ℕ) : ℝ :=
  bin n k * ((k:ℝ) + J * m^8)^(J*m^3) *
    Real.rpow (pinWeight c b J m n k) ((1:ℝ) / (m:ℝ)^2)

def sRWeightsAt (p : Parameters) (c D : ℝ) (J : ℕ) (d : Dim) (L : Side) (i : System) : Prop :=
  ∀ (B : Finset (Torus d L)) (m n : ℕ), regime d J m B.card n → pinSumFacts p c D i B J m n

def SRPinRegimeStatement : Prop :=
  ∀ (d : Dim) (A J m b n : ℕ), A ≤ J → regime d A m b n → regime d J m b n

def SRPinWordStatement : Prop :=
  ∀ (C : ℝ) (A J : ℕ), 0 < C → A+1 ≤ J → 8 ≤ J → 8*C ≤ J →
    ∀ m n k : ℕ, 4 ≤ m → n ≤ A*m^4 →
      8 * wordCost C (n+k) m ≤ ((k:ℝ) + J * m^8)^(J*m^3)

def SRPinRadiusStatement : Prop :=
  ∀ (d : Dim) (A m b n v R : ℕ), extended d A m b n v R →
    (1 + 3 * (R:ℝ))^m ≤ budget d (2*(A:ℝ)^2) m

def SRPinSquareStatement : Prop :=
  ∀ (p : Parameters) (c D : ℝ) (J : ℕ) (d : Dim) (L : Side) (i : System),
    sRFinite (expect (d := d) (L := L) p i ∅) → sRWeightsAt p c D J d L i →
    ∀ (B : Finset (Torus d L)) (m n k : ℕ), regime d J m B.card n →
    ∀ x, expect p i ∅ (fun σ => sRHits n k B σ x ^ 2) ≤ pinWeight c B.card J m n k

def SRPinRootStatement : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (a : X → ℝ) (m : ℕ) (w : ℝ),
    4 ≤ m → 0 ≤ w → w ≤ 1 → (∀ x, a x ≤ w) →
    Real.sqrt (mean a) ≤ Real.rpow w ((1:ℝ)/(m:ℝ)^2)

def SRPinDecayStatement : Prop :=
  ∀ (p : Parameters) (c D : ℝ) (J : ℕ) (d : Dim) (L : Side) (i : System),
    sRFinite (expect (d := d) (L := L) p i ∅) → sRWeightsAt p c D J d L i →
    ∀ (B : Finset (Torus d L)) (m n k : ℕ), regime d J m B.card n →
    rms p i (sRHits n k B) ≤ Real.rpow (pinWeight c B.card J m n k) ((1:ℝ)/(m:ℝ)^2)

def SRPinMultiplyStatement : Prop :=
  ∀ (C c : ℝ) (d : Dim) (A J m b n k R : ℕ) (a h u : ℝ),
    0 < C → 0 ≤ eta d → 0 ≤ h → 0 ≤ u →
    a ≤ bin n k * wordCost C (n+k) m * (1+3*(R:ℝ))^m * (h * (8 * eta d * u)) →
    8 * wordCost C (n+k) m ≤ ((k:ℝ) + J * m^8)^(J*m^3) →
    (1+3*(R:ℝ))^m ≤ budget d (2*(A:ℝ)^2) m →
    u ≤ Real.rpow (pinWeight c b J m n k) ((1:ℝ)/(m:ℝ)^2) →
    a ≤ sRSeriesTerm c b J m n k * (budget d (2*(A:ℝ)^2) m * eta d * h)

def SRPinCompareStatement : Prop :=
  ∀ (d : Dim) (m : ℕ) (D G H : ℝ) (f g : ℕ → ℝ),
    0 ≤ H → (∀ k, 0 ≤ f k) → Summable g → (∑' k, g k) ≤ budget d D m →
    (∀ k, f k ≤ g k * (budget d G m * H)) →
    Summable f ∧ (∑' k, f k) ≤ budget d (D+G) m * H

def SRPinSumStatement : Prop :=
  ∀ (p : Parameters) (C c D : ℝ) (A J : ℕ) (d : Dim) (L : Side) (i : System),
    0 < C → A+1 ≤ J → 8 ≤ J → 8*C ≤ J → 0 ≤ eta d →
    sRPathLaw p d L i → sRWeightsAt p c D J d L i → sRSinglePin p C A d L i →
    pinnedTail p (D + 2*(A:ℝ)^2) A d L i

end Parisi
