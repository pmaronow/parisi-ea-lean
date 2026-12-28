module
public import Parisi.LocalChain.Statements.Algebra

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts Filter

section
variable {d : Dim} {L : Side}

def lcConstant (d : Dim) (L : Side) (c : ℝ) : Form d L :=
  ⟨0, [⟨c, ∅, fun _ => 1⟩]⟩

def lcCap (j : ℕ) (b : Torus d L) : ℝ :=
  if j = 0 then (if b = 0 then 1 else 0) else 2^j / (4 * (d.val : ℝ))

def lcAdvance (s b : Torus d L) (W : ℕ) (G : Torus d L → Form d L) : Form d L :=
  lcWeighted W (convolve s true 0) fun t => lcShift t (G (b-t))

def lcWalk : Chain d L → Torus d L → Form d L
  | [], b => lcConstant d L (if b = 0 then 1 else 0)
  | .mult C :: J, b => lcTimes C (lcWalk J b)
  | .conv s :: J, b => lcAdvance s b (chainWidth J) (fun t => lcWalk J t)

def LCWalkData (J : Chain d L) (n R : ℕ) : Prop :=
  ∀ b : Torus d L,
    let U := lcWalk J b
    U.Valid n (len J + R) ∧ U.mass ≤ lcCap (len J) b ∧ U.width = chainWidth J ∧
    ∀ σ x, U.value σ x = matrix J σ true x (x+b)

end

def LCConstantStatement : Prop :=
  ∀ (d : Dim) (L : Side) (c : ℝ) (n R : ℕ),
    let U := lcConstant d L c
    U.Valid n R ∧ U.mass = |c| ∧ ∀ σ x, U.value σ x = c

def LCZeroWidthStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s b : Torus d L) (n : ℕ),
    let U := lcConstant d L (convolve s true 0 b)
    U.width = 0 ∧ U.Valid n 0 ∧ U.mass ≤ 1 / (2 * (d.val : ℝ)) ∧
      ∀ σ x, U.value σ x = matrix [.conv s] σ true x (x+b)

def LCZeroWidthStepStatement : Prop :=
  LCConstantStatement → LCNormRangeStatement → LCConvolutionStatement → LCZeroWidthStatement

def LCOneStepStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L →
    ∀ (s b : Torus d L) (C : Form d L) (n R : ℕ), C.Small n R →
    let U := lcScale (convolve s false 0 b) (lcShift b C)
    U.Valid n (radius b + R) ∧ U.width = C.width ∧
      U.mass = |convolve s false 0 b| * C.mass ∧
      ∀ σ x, U.value σ x = matrix [.conv s, .mult C] σ false x (x+b)

def LCOneStepFormulaStatement : Prop :=
  LCConvolutionStatement →
    ∀ {d : Dim} {L : Side}, SpectrumFacts d L →
    ∀ (s b : Torus d L) (C : Form d L) (σ : Config d L) x,
      matrix [.conv s, .mult C] σ false x (x+b) = convolve s false 0 b * C.value σ (x+b)

def LCWalkBaseStatement : Prop :=
  LCConstantStatement → ∀ (d : Dim) (L : Side) (n R : ℕ), LCWalkData (d := d) (L := L) [] n R

def LCWalkDiagStatement : Prop :=
  LCNormDiagMulStatement → LCFormProductSitesStatement → LCFormProductSumsStatement →
    ∀ {d : Dim} {L : Side} (C : Form d L) (J : Chain d L) (n R : ℕ),
      C.Small n R → LCWalkData J n R → LCWalkData (.mult C :: J) n R

def LCAdvanceSitesStatement : Prop :=
  LCFormWeightedSitesStatement → LCFormRadiusStatement → LCNormRangeStatement →
    ∀ {d : Dim} {L : Side} (s b : Torus d L) (W n R : ℕ) (G : Torus d L → Form d L),
      (∀ t, (G t).Valid n R ∧ (G t).width = W) → (lcAdvance s b W G).Valid n (R+1)

def LCCapFirstStatement : Prop :=
  ∀ {d : Dim} {L : Side} (c : Vec d L) (b : Torus d L),
    |c b| ≤ 1 / (2 * (d.val : ℝ)) →
      (∑ t, |c t| * lcCap 0 (b-t)) ≤ lcCap 1 b

def LCCapNextStatement : Prop :=
  ∀ {d : Dim} {L : Side} (c : Vec d L) (b : Torus d L) (j : ℕ),
    0 < j → (∑ t, |c t|) ≤ 2 →
      (∑ t, |c t| * lcCap j (b-t)) ≤ lcCap (j+1) b

def LCAdvanceMassStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s b : Torus d L) (W j : ℕ) (G : Torus d L → Form d L),
    (∀ t, (G t).mass ≤ lcCap j t) → (lcAdvance s b W G).mass ≤ lcCap (j+1) b

def LCAdvanceMassStepStatement : Prop :=
  LCFormWeightedSumsStatement → LCFormPullStatement → LCNormRangeStatement →
    LCCapFirstStatement → LCCapNextStatement → LCAdvanceMassStatement

def LCAdvanceValueStatement : Prop :=
  LCFormWeightedSumsStatement → LCFormMoveStatement → LCConvolutionStatement →
    ∀ {d : Dim} {L : Side} (s b : Torus d L) (W : ℕ) (G : Torus d L → Form d L)
      (A : Config d L → Mat d L),
      (∀ t σ x, (G t).value σ x = A σ x (x+t)) →
      ∀ σ x, (lcAdvance s b W G).value σ x = mul (convolve s true) (A σ) x (x+b)

def LCWalkConvStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L) (J : Chain d L) (n R : ℕ),
    LCWalkData J n R → LCWalkData (.conv s :: J) n R

def LCOffsetStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (r : Torus d L) (n R : ℕ),
    chainOK J r n R → LCWalkData J n R

def LCRankScalarStatement : Prop :=
  ∀ (D : ℝ), 6 ≤ D → 2 ≤ Real.log D →
    2 * Real.exp (-(Real.log D)^6 / 2) ≤ (1 / (4*D))^2

def LCRankThresholdStatement : Prop :=
  ∀ᶠ d : Dim in atTop, 6 ≤ (d.val : ℝ) ∧ 2 ≤ Real.log d.val

def LCRankStatement : Prop :=
  ∀ᶠ d : Dim in atTop, ∀ L : Side, Real.sqrt (rho d L) ≤ 1 / (4 * (d.val : ℝ))

def LCEntryScalarStatement : Prop :=
  ∀ (D : ℝ) (j : ℕ), 0 < D →
    (2:ℝ)^j / (4 * D) ≤ 2^j / D ∧
    ∀ (h A B : ℝ), h ≤ 1 / (4 * D) → |A - B| ≤ 2^j * h →
      |B| ≤ 2^j / (4 * D) → |A| ≤ 2^j / D

def LCEntryStatement : Prop :=
  ∀ᶠ d : Dim in atTop, ∀ (L : Side) (J : Chain d L) (r : Torus d L) (n R : ℕ),
    chainOK J r n R → 0 < len J →
    (∀ σ x y, |matrix J σ false x y| ≤ (2:ℝ)^(len J) / d.val) ∧
    ∀ b : Torus d L, ∃ U : Form d L, U.Valid n (len J+R) ∧
      U.mass ≤ (2:ℝ)^(len J) / d.val ∧ U.width ≤ chainWidth J ∧
      ∀ σ x, U.value σ x = matrix J σ true x (x + b)

def LCWeightScalarStatement : Prop :=
  ∀ (d : Dim) (j : ℕ), 1 / (2 * (d.val : ℝ)) ≤ eta d → eta d < 1/2 →
    (2 * eta d)^j ≤ 2 * w d j ∧
    (if j = 0 then 1 else Real.sqrt (2/(d.val : ℝ)) * (2*eta d)^(j-1)) ≤
      Real.sqrt 2 * wRow d j

def LCWeightsStatement : Prop :=
  ∀ᶠ d : Dim in atTop, ∀ (L : Side) (J : Chain d L) (r : Torus d L) (n R : ℕ),
    chainOK J r n R → ∀ σ, OpBound (matrix J σ) (2 * w d (len J)) ∧
      RowBound (matrix J σ) (Real.sqrt 2 * wRow d (len J))

def LCWeightsStepStatement : Prop :=
  (∀ᶠ d : Dim in atTop, ∀ L : Side, SpectrumFacts d L) →
    LCNormStatement → LCWeightScalarStatement → LCWeightsStatement

def LCOffsetLeavesStatement : Prop :=
  LCConstantStatement ∧ LCZeroWidthStepStatement ∧ LCOneStepFormulaStatement ∧
  LCWalkBaseStatement ∧ LCWalkDiagStatement ∧ LCAdvanceSitesStatement ∧ LCCapFirstStatement ∧
  LCCapNextStatement ∧ LCAdvanceMassStepStatement ∧ LCAdvanceValueStatement ∧
  LCRankScalarStatement ∧ LCRankThresholdStatement ∧ LCEntryScalarStatement ∧
  LCWeightScalarStatement ∧ LCWeightsStepStatement

def LCChainStatement : Prop := ∀ᶠ d : Dim in atTop, ∀ L : Side, chainFacts d L

def LCOffsetOutputStatement : Prop :=
  LCZeroWidthStatement ∧ LCOneStepStatement ∧ LCOffsetStatement ∧ LCRankStatement ∧
  LCEntryStatement ∧ LCWeightsStatement ∧ LCChainStatement

end Parisi
