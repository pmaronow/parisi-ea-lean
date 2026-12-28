module
public import Parisi.Spatial.Iteration

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Filter

def oiRadius (m R : ℕ) : ℕ → ℕ
  | 0 => R
  | t+1 => 8 * oiRadius m R t + 4*m + 3

def oiVDepthStatement : Prop :=
  ∀ m n v R t : ℕ, 4 ≤ m → t ≤ 10*m^2 →
    R ≤ oiRadius m R t ∧ n+4*m*t ≤ enlarge 60 m n ∧ v+6*m*t ≤ enlarge 60 m v ∧
    oiRadius m R t + m ≤ 8^t * (R+m)

def oiVRadiusStatement : Prop :=
  ∀ m R t r : ℕ, 4 ≤ m → t ≤ 10*m^2 → r+m ≤ 8^t * (R+m) →
    2 + (r:ℝ) ≤ Real.exp (31*(m:ℝ)^2) * (2 + (R:ℝ))

def oiVRoundingStatement : Prop :=
  ∀ m R r : ℕ, 4 ≤ m → 2 + (r:ℝ) ≤ Real.exp (31*(m:ℝ)^2) * (2 + (R:ℝ)) →
    r ≤ growRadius 60 m R ∧
    ∀ A : ℕ, Real.log (2 + (R:ℝ)) ≤ (A:ℝ)*m^3 →
      Real.log (2 + (r:ℝ)) ≤ ((A+100:ℕ):ℝ)*m^3

def oiVScaleStatement : Prop :=
  ∀ H K : ℝ, ∀ᶠ d : Dim in atTop,
    H ≤ Real.log d.val ∧ K * Real.log d.val ≤ Real.rpow d.val (1/8:ℝ)

def oiVWordStatement : Prop :=
  ∀ (d : Dim) (m : ℕ), 104^2 ≤ Real.log d.val → momentRange d m →
    (m:ℝ)^3 ≤ Real.log d.val ∧ 2 * (8:ℝ)^(4*m) ≤ Real.rpow d.val (1/8:ℝ)

def oiVSiteStatement : Prop :=
  ∀ (d : Dim) (m v u : ℕ), 60 * Real.log d.val ≤ Real.rpow d.val (1/8:ℝ) →
    (m:ℝ)^3 ≤ Real.log d.val → 2 * (8:ℝ)^(4*m) ≤ Real.rpow d.val (1/8:ℝ) →
    (v:ℝ) ≤ Real.rpow d.val (1/8:ℝ) → u ≤ enlarge 60 m v → smallSite d u (4*m)

def oiVPinsStatement : Prop :=
  ∀ (d : Dim) (A m b v : ℕ), 1 ≤ A → (A:ℝ) ≤ Real.log d.val →
    2 * (A:ℝ)^2 * Real.log d.val ≤ Real.rpow d.val (1/8:ℝ) →
    4 ≤ m → (m:ℝ)^20 ≤ A * Real.log d.val → v ≤ A*m^4 → b ≤ A*m^8 →
    momentRange d m ∧ (v:ℝ) + b ≤ Real.rpow d.val (1/8:ℝ)

def oiVExtendStatement : Prop :=
  ∀ (d : Dim) (A m b n v R t r : ℕ), extended d A m b n v R →
    n+4*m*t ≤ enlarge 60 m n → v+6*m*t ≤ enlarge 60 m v →
    Real.log (2 + (r:ℝ)) ≤ ((A+100:ℕ):ℝ)*m^3 →
    extended d (A+100) m b (n+4*m*t) (v+6*m*t) r

def oiEnvelopeStatement : Prop :=
  (∀ m n v R t : ℕ, 4 ≤ m → t ≤ 10*m^2 →
    R ≤ oiRadius m R t ∧ n+4*m*t ≤ enlarge 60 m n ∧ v+6*m*t ≤ enlarge 60 m v ∧
    oiRadius m R t ≤ growRadius 60 m R) ∧
  (∀ᶠ d : Dim in atTop, ∀ m v t : ℕ, momentRange d m →
    (v:ℝ) ≤ Real.rpow d.val (1/8:ℝ) → t ≤ 10*m^2 → smallSite d (v+6*m*t) (4*m)) ∧
  ∀ A : ℕ, 1 ≤ A → ∀ᶠ d : Dim in atTop, ∀ m b n v R : ℕ, extended d A m b n v R →
    momentRange d m ∧ (v:ℝ) ≤ Real.rpow d.val (1/8:ℝ) ∧
    ∀ t : ℕ, t ≤ 10*m^2 →
      extended d (A+100) m b (n+4*m*t) (v+6*m*t) (oiRadius m R t)

end Parisi
