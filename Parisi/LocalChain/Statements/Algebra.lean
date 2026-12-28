module
public import Parisi.LocalChain.Statements.Forms
public import Parisi.LocalChain.Statements.Norm

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

def LCKernelStatement : Prop :=
  ∀ {d : Dim} {L : Side},
    let K := torusK d L
    ValidProfile K ∧ (∀ x y z, K (x+z) (y+z) = K x y) ∧
      (∀ x y a, K (a-x) (a-y) = K x y)

def LCKernelStepStatement : Prop := GeometryStatement → LCKernelStatement

def LCMulCovStatement : Prop :=
  ∀ {d : Dim} {L : Side} (A B C D : Mat d L) (e : Equiv.Perm (Torus d L)),
    (∀ x y, A x y = C (e x) (e y)) → (∀ x y, B x y = D (e x) (e y)) →
    ∀ x y, mul A B x y = mul C D (e x) (e y)

def LCConvolutionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L) (q : Bool),
    (q = false → SpectrumFacts d L) →
    let T := convolve s q
    (∀ x y, T x y = T y x) ∧ (∀ x y z, T (x+z) (y+z) = T x y) ∧
      (∀ x y a, T (a-x) (a-y) = T x y)

def LCConvolutionStepStatement : Prop :=
  LCKernelStatement → LCMulCovStatement → LCConvolutionStatement

def LCKDiffStatement : Prop :=
  ∀ {d : Dim} {L : Side} (s : Torus d L) (v : Vec d L),
    diff s (act (torusK d L) v) = act (torusK d L) (diff s v)

def LCKDiffStepStatement : Prop := LCKernelStatement → LCKDiffStatement

def LCLowStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L →
    (∀ (s : Torus d L) (a b : ℕ) (σ : Config d L),
      act (mul (torusK d L) (low d L)) (phiDiff s a b σ) =
        act (low d L) (raw s a b σ)) ∧
    ∀ σ, gradLo d L σ = act (convolve (0 : Torus d L)) (phiDiff (unit d L) 0 1 σ)

def LCLowStepStatement : Prop :=
  LCNormActMulStatement → LCNormShiftActStatement → LCKernelStatement → LCKDiffStatement →
    LCLowStatement

def LCSplitStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L →
    ∀ (s : Torus d L) (a b : ℕ) (σ : Config d L),
      row s a b σ = highField s a b σ + act (convolve s) (phiDiff s a b σ)

def LCSplitStepStatement : Prop :=
  LCLowStatement → LCNormShiftActStatement → LCSplitStatement

def LCFormReflectionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F : Form d L) (r : Torus d L),
    (IsOdd r F.value → ∀ σ x a, F.value (flipped σ a) x = -F.value σ (a-r-x)) ∧
    (IsEven r F.value → ∀ σ x a, F.value (flipped σ a) x = F.value σ (a-r-x))

def LCFactorReflectionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (f : Factor d L) (r : Torus d L) (n R : ℕ),
    chainOK [f] r n R → ∀ q, (q = false → SpectrumFacts d L) →
    ∀ σ x y a, factorValue q (flipped σ a) f x y = factorValue q σ f (a-r-x) (a-r-y)

def LCFactorReflectionStepStatement : Prop :=
  LCConvolutionStatement → LCFormReflectionStatement → LCFactorReflectionStatement

def LCReflectStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (r : Torus d L) (n R : ℕ),
    chainOK J r n R → ∀ q, (q = false → SpectrumFacts d L) →
    ∀ σ x y a, matrix J (flipped σ a) q x y = matrix J σ q (a-r-x) (a-r-y)

def LCReflectStepStatement : Prop :=
  LCFactorReflectionStatement → LCMulCovStatement → LCReflectStatement

def LCShapeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J M : Chain d L) (r : Torus d L) (n R : ℕ),
    len (J ++ M) = len J + len M ∧ chainWidth (J ++ M) = chainWidth J + chainWidth M ∧
    (chainOK (J ++ M) r n R ↔ chainOK J r n R ∧ chainOK M r n R) ∧
    len J.reverse = len J ∧ chainWidth J.reverse = chainWidth J ∧
    (chainOK J.reverse r n R ↔ chainOK J r n R) ∧
    (ends J.reverse ↔ starts J)

def LCAppendStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J M : Chain d L) (σ : Config d L) (q : Bool),
    matrix (J ++ M) σ q = mul (matrix J σ q) (matrix M σ q)

def LCReverseStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (σ : Config d L) (q : Bool),
    (q = false → SpectrumFacts d L) → ∀ x y, matrix J.reverse σ q x y = matrix J σ q y x

def LCReverseStepStatement : Prop :=
  LCAppendStatement → LCConvolutionStatement → LCReverseStatement

def LCApplyOddStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L →
    ∀ (J : Chain d L) (F : Form d L) (r : Torus d L) (n R : ℕ),
      chainOK J r n R → IsOdd r F.value →
      IsOdd r (applyChain J F.value) ∧ IsOdd r (applyChain J.reverse F.value)

def LCApplyOddStepStatement : Prop :=
  LCReflectStatement → LCFormReflectionStatement → LCShapeStatement → LCApplyOddStatement

def LCMergeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J M : Chain d L) (A B : Form d L) (r : Torus d L) (n R : ℕ),
    let U := J ++ (.mult A :: .mult B :: M)
    let V := J ++ (.mult (lcTimes A B) :: M)
    chainOK U r n R → chainOK V r n R ∧ len V = len U ∧ chainWidth V = chainWidth U ∧
      ∀ σ q, matrix V σ q = matrix U σ q

def LCMergeStepStatement : Prop :=
  LCShapeStatement → LCAppendStatement → LCNormDiagMulStatement →
    LCFormProductSumsStatement → LCFormSmallProductStatement → LCMergeStatement

def LCStripStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (r : Torus d L) (n R : ℕ), chainOK J r n R →
    ∃ (A : Form d L) (M : Chain d L), A.Small n R ∧ IsEven r A.value ∧
      chainOK M r n R ∧ starts M ∧ len M = len J ∧ A.width + chainWidth M = chainWidth J ∧
      (starts J → M = J) ∧ (ends J → ends M) ∧
      ∀ σ q x y, matrix J σ q x y = A.value σ x * matrix M σ q x y

def LCStripStepStatement : Prop :=
  LCNormDiagMulStatement → LCFormProductSumsStatement → LCFormSmallProductStatement →
    LCStripStatement

def LCTrimStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L →
    ∀ (J : Chain d L) (r : Torus d L) (n R : ℕ), chainOK J r n R →
    ∃ (A B : Form d L) (M : Chain d L), A.Small n R ∧ IsEven r A.value ∧
      B.Small n R ∧ IsEven r B.value ∧ chainOK M r n R ∧ starts M ∧ ends M ∧
      len M = len J ∧ A.width + chainWidth M + B.width = chainWidth J ∧
      ∀ σ q x y, matrix J σ q x y = A.value σ x * matrix M σ q x y * B.value σ y

def LCStripRightStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L →
    ∀ (J : Chain d L) (r : Torus d L) (n R : ℕ), chainOK J r n R → starts J →
    ∃ (B : Form d L) (M : Chain d L), B.Small n R ∧ IsEven r B.value ∧
      chainOK M r n R ∧ starts M ∧ ends M ∧ len M = len J ∧
      chainWidth M + B.width = chainWidth J ∧
      ∀ σ q x y, matrix J σ q x y = matrix M σ q x y * B.value σ y

def LCStripRightStepStatement : Prop :=
  LCStripStatement → LCShapeStatement → LCReverseStatement → LCStripRightStatement

def LCAbsorbStatement : Prop :=
  ∀ {d : Dim} {L : Side}, SpectrumFacts d L →
    ∀ (J : Chain d L) (F G : Form d L) (r : Torus d L) (n R : ℕ),
      chainOK J r n R → F.Small n R → G.Small n R → IsOdd r G.value →
      ∃ (H U : Form d L) (M : Chain d L), H.Small n R ∧ U.Small n R ∧
        IsOdd r U.value ∧ chainOK M r n R ∧ starts M ∧ ends M ∧ len M = len J ∧
        H.width + chainWidth M + U.width = F.width + chainWidth J + G.width ∧
        ∀ σ x, F.value σ x * applyChain J G.value σ x =
          H.value σ x * applyChain M U.value σ x

def LCAbsorbStepStatement : Prop :=
  LCTrimStatement → LCFormSmallProductStatement → LCFormProductSumsStatement → LCAbsorbStatement

def LCAlgebraLeavesStatement : Prop :=
  LCKernelStepStatement ∧ LCMulCovStatement ∧ LCConvolutionStepStatement ∧
  LCKDiffStepStatement ∧ LCLowStepStatement ∧ LCSplitStepStatement ∧
  LCFormReflectionStatement ∧ LCFactorReflectionStepStatement ∧ LCReflectStepStatement ∧
  LCShapeStatement ∧ LCAppendStatement ∧ LCReverseStepStatement ∧ LCApplyOddStepStatement ∧
  LCMergeStepStatement ∧ LCStripStepStatement ∧ LCStripRightStepStatement ∧ LCAbsorbStepStatement

def LCAlgebraStatement : Prop :=
  LCKernelStatement ∧ LCConvolutionStatement ∧ LCLowStatement ∧ LCSplitStatement ∧
  LCReflectStatement ∧ LCShapeStatement ∧ LCAppendStatement ∧ LCReverseStatement ∧
  LCApplyOddStatement ∧ LCMergeStatement ∧ LCTrimStatement ∧ LCAbsorbStatement

end Parisi
