module
public import Parisi.MomentBound.Statements.Self

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Filter

def mbLarge (K : ℝ) (D : ℝ) : Prop :=
  16 ≤ D ∧ 4*(K+8) ≤ Real.rpow D (1/3:ℝ) ∧ D^3 * Real.exp (-D/4) ≤ 1 ∧
    2 ≤ Real.rpow D (9/20:ℝ)

def mbPinRange (d : Dim) (m : ℕ) : Prop :=
  2 ≤ Real.sqrt (Real.log d.val) ∧ 2 ≤ Real.rpow (Real.log d.val) (9/20:ℝ) ∧
    (m:ℝ) ≤ Real.sqrt (Real.log d.val) ∧ smallError d ≤ mbFloor d m

def mbMargin (K : ℝ) (d : Dim) (m : ℕ) : Prop :=
  2 * mbA K m * eta d ≤ 1/4 ∧
  Real.sqrt (4 * Real.exp (-(Real.log d.val)^5 / 2)) ≤ mbFloor d m ∧
  mbPinRange d m

def MbLogsStatement : Prop :=
  ∀ K : ℝ, ∀ᶠ d : Dim in atTop, mbLarge K (Real.log d.val) ∧ momentRange d 4

def MbOrdersStatement : Prop :=
  ∀ (D : ℝ) (m : ℕ), 16 ≤ D → (m:ℝ) ≤ Real.rpow D (1/6:ℝ) →
    (m:ℝ)^4 ≤ Real.rpow D (2/3:ℝ) ∧
    2 ≤ Real.sqrt D ∧ (m:ℝ) ≤ Real.sqrt D ∧ 2 * (m:ℝ) ≤ D

def MbDecayStatement : Prop :=
  ∀ (d : Dim) (m : ℕ), 16 ≤ Real.log d.val → 2 * (m:ℝ) ≤ Real.log d.val →
    Real.sqrt (4 * Real.exp (-(Real.log d.val)^5 / 2)) ≤ mbFloor d m ∧
    smallError d ≤ mbFloor d m

def MbAbsorbStatement : Prop :=
  ∀ (K : ℝ) (d : Dim) (m : ℕ), 130 ≤ K → mbLarge K (Real.log d.val) →
    (m:ℝ)^4 ≤ Real.rpow (Real.log d.val) (2/3:ℝ) →
    2 * mbA K m * eta d ≤ 1/4

def MbThresholdStatement : Prop :=
  ∀ K : ℝ, 130 ≤ K → ∀ᶠ d : Dim in atTop,
    ∀ m : ℕ, momentRange d m → mbMargin K d m

def mbH (K : ℝ) (m : ℕ) : ℝ := (8 * mbA K m)^m

def MbYoungStatement : Prop :=
  ∀ (m : ℕ) (M B : ℝ), 4 ≤ m → 0 ≤ M → 0 ≤ B →
    B * Real.rpow M (1 - 1/(m:ℝ)) ≤ M + B^m

def MbPowersStatement : Prop :=
  ∀ (d : Dim) (m : ℕ), 4 ≤ m →
    (1/(d.val:ℝ))^m = mbFloor d m ∧
    (1/(d.val:ℝ)) * (1/(d.val:ℝ))^(2*m-2) ≤ mbFloor d m ∧
    0 < mbFloor d m ∧ mbFloor d m ≤ 1 ∧ 0 ≤ eta d

def MbMainTermStatement : Prop :=
  ∀ (d : Dim) (m : ℕ) (M A : ℝ), 0 ≤ A →
    (1/(d.val:ℝ))^m = mbFloor d m →
    (1/(d.val:ℝ)) * (1/(d.val:ℝ))^(2*m-2) ≤ mbFloor d m →
    (8*A*(1/(d.val:ℝ))) * Real.rpow M (1 - 1/(m:ℝ)) ≤ M + (8*A*(1/(d.val:ℝ)))^m →
    A * ((1/(d.val:ℝ)) * mbLoss d m M) ≤ M/8 + ((8*A)^m/8 + A) * mbFloor d m

def MbSquaresStatement : Prop :=
  ∀ (m : ℕ) (M t : ℝ), 0 ≤ M → 0 ≤ t → t ≤ 1 →
    (2*t + Real.sqrt M) * Real.sqrt M ≤ 2*M + t ∧
    2^m * Real.sqrt M * t ≤ M/8 + 2 * 4^m * t

def MbCostStatement : Prop :=
  ∀ (K : ℝ) (m : ℕ), 130 ≤ K → 4 ≤ m →
    1 ≤ (4:ℝ)^m ∧ (4:ℝ)^m ≤ mbA K m ∧ mbA K m ≤ mbH K m ∧
    16 * mbH K m ≤ mbCost (K+10) m

def MbRearrangeStatement : Prop :=
  ∀ (M X t A H R η : ℝ), 0 ≤ M → 0 ≤ t → 0 ≤ η →
    1 ≤ R → R ≤ A → A ≤ H → 2*A*η ≤ 1/4 →
    M ≤ A * (X + η * (2*t + Real.sqrt M) * Real.sqrt M) + (M/8 + 2*R*t) →
    A * X ≤ M/8 + (H/8 + A)*t →
    (2*t + Real.sqrt M) * Real.sqrt M ≤ 2*M + t →
    M ≤ 16 * H * t

def MbCloseStatement : Prop :=
  ∀ (K : ℝ) (d : Dim) (m : ℕ) (M : ℝ), 130 ≤ K → 4 ≤ m → 0 ≤ M →
    2 * mbA K m * eta d ≤ 1/4 → mbSelf K d m M → M ≤ mbCost (K+10) m * mbFloor d m

end Parisi
