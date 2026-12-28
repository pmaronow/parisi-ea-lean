module
public import Parisi.Spatial.Fields

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Spatial

def LCNormActMulStatement : Prop :=
  ∀ {d : Dim} {L : Side} (A B : Mat d L) (v : Vec d L),
    act (mul A B) v = act A (act B v)

def LCNormDiagMulStatement : Prop :=
  ∀ {d : Dim} {L : Side} (v : Vec d L) (A : Mat d L) x y,
    mul (diag v) A x y = v x * A x y

def LCNormIdentityStatement : Prop :=
  ∀ (d : Dim) (L : Side), OpBound (identity d L) 1 ∧ RowBound (identity d L) 1

def LCNormDualStatement : Prop :=
  ∀ {d : Dim} {L : Side} (u v w : Vec d L) (a b : ℝ),
    sizeSq u ≤ a^2 → sizeSq w ≤ b^2 * sizeSq v →
    sizeSq v = ip u w → sizeSq v ≤ (a*b)^2

def LCNormEntryStatement : Prop :=
  ∀ {d : Dim} {L : Side} (A : Mat d L) (a : ℝ),
    RowBound A a → ∀ x y, |A x y| ≤ a

def LCNormDiagOpStatement : Prop :=
  ∀ {d : Dim} {L : Side} (v : Vec d L), (∀ x, |v x| ≤ 1) → OpBound (diag v) 1

def LCNormScaledRowStatement : Prop :=
  ∀ {d : Dim} {L : Side} (v : Vec d L) (A M : Mat d L) (a : ℝ),
    (∀ x, |v x| ≤ 1) → (∀ x y, M x y = v x * A x y) → RowBound A a → RowBound M a

def LCNormKScalarStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L),
    let q := 1 / (2 * (d.val : ℝ))
    0 < q ∧ q ≤ 1 ∧ 0 ≤ torusK d L 0 s ∧ torusK d L 0 s ≤ q

def LCNormUSumStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L),
    (∀ x y, 0 ≤ torusK d L x y) → (∀ x, (∑ y, torusK d L x y) = 1) →
    0 ≤ torusK d L 0 s → torusK d L 0 s ≤ 1 →
    ∀ x, (∑ y, |convolve s true x y|) ≤ 2

def LCNormUSupportStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L), (∀ x, torusK d L x x = 0) →
    0 ≤ torusK d L 0 s → torusK d L 0 s ≤ 1 / (2 * (d.val : ℝ)) →
    ∀ x y, |convolve s true x y| ≤ 1 / (2 * (d.val : ℝ)) ∧
      (convolve s true x y ≠ 0 → torusDist x y ≤ 1)

def LCNormShiftActStatement : Prop :=
  ∀ {d : Dim} {L : Side} (A : Mat d L) (c : ℝ) (v : Vec d L),
    act (fun x y => A x y + c * identity d L x y) v =
      fun x => act A v x + c * v x

def LCNormShiftSquareStatement : Prop :=
  ∀ {d : Dim} {L : Side} (u v : Vec d L) (c B : ℝ),
    sizeSq u ≤ B → c^2 * sizeSq v ≤ B →
    sizeSq (fun x => u x + c * v x) ≤ 4 * B

def LCNormRowScalarStatement : Prop :=
  ∀ (d : Dim) (c : ℝ),
    let q := 1 / (2 * (d.val : ℝ))
    0 < q → q ≤ 1 → 0 ≤ c → c ≤ q →
    c^2 ≤ q ∧ 4 * q = (Real.sqrt (2 / (d.val : ℝ)))^2

def LCNormRemovedStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L),
    mul (high d L) (torusK d L) = mul (torusK d L) (high d L) →
    convolve s true - convolve s false = mul (high d L) (torusK d L)

def LCNormTransportStatement : Prop :=
  ∀ {d : Dim} {L : Side} (U M : Mat d L) (E : ℝ),
    (∀ x, (∑ y, |U x y|) ≤ 2) → 0 ≤ E → (∀ x y, |M x y| ≤ E) →
    ∀ x y, |mul U M x y| ≤ 2*E

def LCNormTelescopeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (T U A B : Mat d L) x y,
    |mul T A x y - mul U B x y| ≤
      |mul (U - T) A x y| + |mul U (A - B) x y|

def LCNormContractStatement : Prop :=
  ∀ {d : Dim} {L : Side} (A : Mat d L) (j : ℕ),
    0 ≤ eta d → eta d < 1/2 → OpBound A ((2 * eta d)^j) → OpBound A 1

def LCNormErrorScalarStatement : Prop :=
  ∀ (j : ℕ) (h : ℝ), 0 ≤ h →
    0 ≤ ((2:ℝ)^j - 1) * h ∧
    h + 2 * (((2:ℝ)^j - 1) * h) = ((2:ℝ)^(j+1) - 1) * h ∧
    ((2:ℝ)^j - 1) * h ≤ 2^j * h

def LCNormLeavesStatement : Prop :=
  LCNormActMulStatement ∧ LCNormDiagMulStatement ∧ LCNormIdentityStatement ∧
  LCNormDualStatement ∧ LCNormEntryStatement ∧ LCNormDiagOpStatement ∧
  LCNormScaledRowStatement ∧ LCNormKScalarStatement ∧ LCNormUSumStatement ∧
  LCNormUSupportStatement ∧ LCNormShiftActStatement ∧ LCNormShiftSquareStatement ∧
  LCNormRowScalarStatement ∧ LCNormRemovedStatement ∧ LCNormTransportStatement ∧
  LCNormTelescopeStatement ∧ LCNormContractStatement ∧ LCNormErrorScalarStatement

def LCNormOpMulStatement : Prop :=
  ∀ {d : Dim} {L : Side} (A B : Mat d L) (a b : ℝ),
    OpBound A a → OpBound B b → OpBound (mul A B) (a*b)

def LCNormRowMulStatement : Prop :=
  ∀ {d : Dim} {L : Side} (A B : Mat d L) (a b : ℝ),
    RowBound A a → OpBound B b → RowBound (mul A B) (a*b)

def LCNormShiftOpStatement : Prop :=
  ∀ {d : Dim} {L : Side} (A : Mat d L) (a c : ℝ), OpBound A a → 0 ≤ c → c ≤ a →
    OpBound (fun x y => A x y + c * identity d L x y) (2*a)

def LCNormShiftRowStatement : Prop :=
  ∀ {d : Dim} {L : Side} (A : Mat d L) (c : ℝ),
    let q := 1 / (2 * (d.val : ℝ))
    0 < q → q ≤ 1 → 0 ≤ c → c ≤ q → RowBound A (Real.sqrt q) →
    RowBound (fun x y => A x y + c * identity d L x y) (Real.sqrt (2 / (d.val : ℝ)))

def LCNormRangeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L), (∑ t, |convolve s true 0 t|) ≤ 2 ∧
    ∀ t, |convolve s true 0 t| ≤ 1 / (2 * (d.val : ℝ)) ∧
      (convolve s true 0 t ≠ 0 → radius t ≤ 1)

def LCNormFactorBounds {d : Dim} {L : Side} (s : Torus d L) : Prop :=
  OpBound (convolve s) (2 * eta d) ∧
  RowBound (convolve s) (Real.sqrt (2 / (d.val : ℝ))) ∧
  RowBound (convolve s true - convolve s false) (Real.sqrt (rho d L)) ∧
  ∀ x, (∑ y, |convolve s true x y|) ≤ 2

def LCNormFactorStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L → ValidProfile (torusK d L) →
    (∀ x, (∑ y, torusK d L x y) = 1) →
    (∀ x, (∑ y, torusK d L x y ^ 2) = 1 / (2 * (d.val : ℝ))) →
    ∀ s : Torus d L, LCNormFactorBounds s

def LCNormPair {d : Dim} {L : Side} (j : ℕ) (A B : Mat d L) : Prop :=
  OpBound A ((2 * eta d)^j) ∧
  RowBound A (if j = 0 then 1 else Real.sqrt (2/(d.val : ℝ)) * (2*eta d)^(j-1)) ∧
  ∀ x y, |A x y - B x y| ≤ ((2:ℝ)^j - 1) * Real.sqrt (rho d L)

def LCNormEmptyStatement : Prop :=
  ∀ (d : Dim) (L : Side), LCNormPair 0 (identity d L) (identity d L)

def LCNormDiagStepStatement : Prop :=
  ∀ {d : Dim} {L : Side} (j : ℕ) (A B : Mat d L) (v : Vec d L),
    (∀ x, |v x| ≤ 1) → LCNormPair j A B →
    LCNormPair j (mul (diag v) A) (mul (diag v) B)

def LCNormErrorStepStatement : Prop :=
  ∀ {d : Dim} {L : Side} (j : ℕ) (A B : Mat d L) (s : Torus d L),
    0 ≤ eta d → eta d < 1/2 → LCNormFactorBounds s → LCNormPair j A B →
    ∀ x y, |mul (convolve s) A x y - mul (convolve s true) B x y| ≤
      ((2:ℝ)^(j+1) - 1) * Real.sqrt (rho d L)

def LCNormConvStepStatement : Prop :=
  ∀ {d : Dim} {L : Side} (j : ℕ) (A B : Mat d L) (s : Torus d L),
    0 ≤ eta d → eta d < 1/2 → LCNormFactorBounds s → LCNormPair j A B →
    LCNormPair (j+1) (mul (convolve s) A) (mul (convolve s true) B)

def LCNormInductionStatement : Prop :=
  ∀ {d : Dim} {L : Side}, 0 ≤ eta d → eta d < 1/2 →
    (∀ s : Torus d L, LCNormFactorBounds s) →
    ∀ (J : Chain d L) (r : Torus d L) (n R : ℕ), chainOK J r n R →
      ∀ σ, LCNormPair (len J) (matrix J σ) (matrix J σ true)

def LCNormStatement : Prop :=
  ∀ᶠ d : Dim in atTop, ∀ (L : Side) (J : Chain d L) (r : Torus d L) (n R : ℕ),
    chainOK J r n R →
    let j := len J
    (∀ σ, OpBound (matrix J σ) ((2 * eta d)^j) ∧
      RowBound (matrix J σ) (if j = 0 then 1 else Real.sqrt (2/(d.val : ℝ)) * (2*eta d)^(j-1))) ∧
    ∀ σ x y, |matrix J σ false x y - matrix J σ true x y| ≤ 2^j * Real.sqrt (rho d L)

end Parisi
