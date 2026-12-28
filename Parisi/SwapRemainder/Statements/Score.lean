module
public import Parisi.SwapRemainder.Statements.Base

@[expose] public section
noncomputable section
open Set
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def sRScoreWord (n j : ℕ) (x s : Torus d L) (U : Test d L) : Test d L :=
  fun σ => U σ * ∏ r ∈ Finset.range j, score (n+2*r) x s σ

def sRScorePower (m : ℕ) (x s : Torus d L) (a a' : ℕ) : Test d L :=
  fun σ => |row s a a' σ x| ^ (2*m)

def SRScoreSupportStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n j : ℕ) (x s : Torus d L) (U : Test d L), First n U →
    First (n+2*j) (sRScoreWord n j x s U)

def SRScoreWithinStatement : Prop :=
  ∀ F : ℕ → ℝ → ℝ,
    (∀ j : ℕ, ∀ θ ∈ Icc (0:ℝ) 1, HasDerivWithinAt (F j) (F (j+1) θ) (Icc 0 1) θ) →
    (∀ j : ℕ, ContDiffOn ℝ j (F 0) (Icc 0 1)) ∧
      ∀ j : ℕ, EqOn (iteratedDerivWithin j (F 0) (Icc 0 1)) (F j) (Icc 0 1)

def SRScoreIterationStatement : Prop :=
  ∀ (p : Parameters) (D : ℝ) (d : Dim) (L : Side) (i : System), scoreFacts p D d L →
    ∀ (n : ℕ) (x s : Torus d L) (U : Test d L), 1 ≤ n → s ≠ 0 → First n U →
      let f := along p i ∅ x s U
      (∀ j : ℕ, ContDiffOn ℝ j f (Icc 0 1)) ∧
        ∀ j : ℕ, ∀ θ ∈ Icc (0:ℝ) 1,
          iteratedDerivWithin j f (Icc 0 1) θ =
            p.t^j * along p i ∅ x s (sRScoreWord n j x s U) θ

def SRScoreShellStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x y : Torus d L), torusDist x y = 1 → y ∈ (neighbors x).val

def SRScoreKernelStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : Torus d L), (∑ y, torusK d L x y) ≤ 1

def SRScoreKernelFromShellStatement : Prop :=
  SRScoreShellStatement → SRScoreKernelStatement

def SRScoreRowsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (σ : Config d L) (a a' : ℕ),
    |row s a a' σ x| ≤ 4 ∧ |pairScore x s σ a a'| ≤ 2 * |row s a a' σ x|

def SRScoreRowsFromKernelStatement : Prop :=
  SRScoreKernelStatement → SRScoreRowsStatement

def SRScorePairStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m H : ℕ) (x s : Torus d L) (a a' : ℕ), a < a' → a' < H →
    First H (sRScorePower m x s a a') ∧
    ∀ E : Test d L → ℝ, sRPair E → E (sRScorePower m x s a a') = E (sRScorePower m x s 0 1)

def SRScoreTranslateStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System), auxFacts p d L →
    ∀ (m : ℕ) (x s : Torus d L), First 2 (sRScorePower m 0 s 0 1) →
      expect p i ∅ (sRScorePower m x s 0 1) = rowMoment p i m s

def sRScoreMoments (E : Test d L → ℝ) (m : ℕ) (x s : Torus d L) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ H a a' : ℕ, a < a' → a' < H →
    First H (sRScorePower m x s a a') ∧ E (sRScorePower m x s a a') ≤ B

def SRScoreMomentsStatement : Prop :=
  ∀ (p : Parameters) (D : ℝ) (d : Dim) (L : Side) (i : System), 0 < D → auxFacts p d L →
    scoreFacts p D d L → sRPathLaw p d L i →
    ∀ (m : ℕ) (x s : Torus d L), s ≠ 0 → ∀ θ ∈ Icc (0:ℝ) 1,
      0 ≤ rowMoment p i m s ∧
      sRScoreMoments (fun U => along p i ∅ x s U θ) m x s (D * rowMoment p i m s)

def sRScoreSum (h : ℕ) (v : ℕ → ℕ → ℝ) : ℝ :=
  (∑ a' ∈ Finset.range h, ∑ a ∈ Finset.range a', v a a') +
    h * (∑ a ∈ Finset.range h, v a h) + ((h+1).choose 2 : ℝ) * v h (h+1)

def SRScoreTriangleStatement : Prop :=
  SRScoreRowsStatement →
    ∀ (d : Dim) (L : Side) (H h : ℕ) (x s : Torus d L) (w : SRTuple d L H → ℝ),
      (∀ z, 0 ≤ w z) →
      (∑ z, w z * |score h x s (sRFill z)|) ≤
        2 * sRScoreSum h (fun a a' => ∑ z, w z * |row s a a' (sRFill z) x|)

def SRScoreCountStatement : Prop :=
  ∀ (H h : ℕ) (v : ℕ → ℕ → ℝ) (B : ℝ), h+2 ≤ H → 0 ≤ B →
    (∀ a a' : ℕ, a < a' → a' < H → v a a' ≤ B) →
    2 * sRScoreSum h v ≤ 6 * (H:ℝ)^2 * B

def SRScorePeelStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H h : ℕ) (x s : Torus d L) (w : SRTuple d L H → ℝ)
    (B : ℝ), h+2 ≤ H → (∀ z, 0 ≤ w z) → 0 ≤ B →
    (∀ a a' : ℕ, a < a' → a' < H → (∑ z, w z * |row s a a' (sRFill z) x|) ≤ B) →
      (∑ z, w z * |score h x s (sRFill z)|) ≤ 6 * (H:ℝ)^2 * B

def sRScoreProducts (H j : ℕ) (x s : Torus d L) (w : SRTuple d L H → ℝ) (B : ℝ) : Prop :=
  ∀ a a' : ℕ → ℕ, (∀ r < j, a r < a' r ∧ a' r < H) →
    (∑ z, w z * ∏ r ∈ Finset.range j, |row s (a r) (a' r) (sRFill z) x|) ≤ B

def SRScoreInductionStatement : Prop :=
  SRScorePeelStatement →
    ∀ (d : Dim) (L : Side) (H n j : ℕ) (x s : Torus d L) (w : SRTuple d L H → ℝ)
      (B : ℝ), n+2*j ≤ H → (∀ z, 0 ≤ w z) → 0 ≤ B → sRScoreProducts H j x s w B →
      (∑ z, w z * ∏ r ∈ Finset.range j, |score (n+2*r) x s (sRFill z)|) ≤
        (6 * (H:ℝ)^2)^j * B

def sRScoreCharge (E : Test d L → ℝ) (H j : ℕ) (x s : Torus d L) (U : Test d L)
    (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ q : SRTuple d L H → ℝ, (∀ z, 0 ≤ q z) →
    (∀ V : Test d L, First H V → E V = ∑ z, q z * V (sRFill z)) →
    sRScoreProducts H j x s (fun z => q z * |U (sRFill z)|) B

def SRScoreWeightStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H n j : ℕ) (x s : Torus d L) (U : Test d L)
    (q : SRTuple d L H → ℝ) (t B : ℝ), (∀ z, 0 ≤ q z) → 0 ≤ t →
    (∑ z, q z * |U (sRFill z)| * ∏ r ∈ Finset.range j, |score (n+2*r) x s (sRFill z)|) ≤
        (6 * (H:ℝ)^2)^j * B →
      |t^j * ∑ z, q z * sRScoreWord n j x s U (sRFill z)| ≤ (6 * t * (H:ℝ)^2)^j * B

def SRScoreEstimateStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H n j : ℕ) (x s : Torus d L) (U : Test d L)
    (E : Test d L → ℝ) (t B : ℝ), n+2*j ≤ H → First n U → sRFinite E → 0 ≤ t →
    sRScoreCharge E H j x s U B →
      |t^j * E (sRScoreWord n j x s U)| ≤ (6 * t * (H:ℝ)^2)^j * B

def SRScoreCrudeStatement : Prop :=
  SRScoreRowsStatement →
    ∀ (d : Dim) (L : Side) (H j : ℕ) (x s : Torus d L) (U : Test d L)
      (E : Test d L → ℝ), First H U → sRFinite E →
      0 ≤ E (fun σ => |U σ|) ∧ sRScoreCharge E H j x s U (4^j * E (fun σ => |U σ|))

def SRScoreMeanStatement : Prop :=
  ∀ (A : Type) [Fintype A] (q : ℕ) (w : A → ℝ) (v : ℕ → A → ℝ) (B : ℝ),
    0 < q → (∀ z, 0 ≤ w z) → (∀ r < q, (∑ z, w z * |v r z|^q) ≤ B) →
      (∑ z, w z * ∏ r ∈ Finset.range q, |v r z|) ≤ B

def SRScoreTopStatement : Prop :=
  SRScoreMeanStatement →
    ∀ (d : Dim) (L : Side) (H m : ℕ) (x s : Torus d L) (U : Test d L)
      (E : Test d L → ℝ) (B : ℝ), 0 < m → UnitTest U → sRFinite E → sRScoreMoments E m x s B →
      sRScoreCharge E H (2*m) x s U B

def SRScoreCostsStatement : Prop :=
  ∀ t D : ℝ, 0 < t → 0 < D → ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, 1 ≤ n → 4 ≤ m →
    let H := n+4*m
    (∀ j < 2*m, (6 * t * (H:ℝ)^2)^j * 4^j ≤ wordCost C n m) ∧
      (6 * t * (H:ℝ)^2)^(2*m) * D ≤ wordCost C n m

def SRScoreJetsStatement : Prop :=
  ∀ (p : Parameters) (D : ℝ), 0 < D → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (d : Dim) (L : Side) (i : System), auxFacts p d L → scoreFacts p D d L →
      sRPathLaw p d L i → sRJets p C d L i

end Parisi
