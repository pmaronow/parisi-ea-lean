module
public import Parisi.SwapRemainder.Statements.Base

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Spatial

def SROddEtaStatement : Prop :=
  ∀ᶠ d : Dim in atTop, 0 ≤ 2 * eta d ∧ 2 * eta d ≤ 1

def SROddFormStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Form d L) (n R : ℕ), F.Small n R →
    FieldFirst n F.value ∧ ∀ σ x, |F.value σ x| ≤ 1

def SROddMatrixStatement : Prop :=
  ∀ (d : Dim) (L : Side) (J : Chain d L) (n : ℕ),
    (∀ C, Factor.mult C ∈ J → FieldFirst n C.value) →
      ∀ x y, First n (fun σ => matrix J σ false x y)

def SROddBoundsStatement : Prop :=
  ∀ (d : Dim) (L : Side), 0 ≤ 2 * eta d → 2 * eta d ≤ 1 →
    chainFacts d L → columnFacts d L →
    ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L), oriented N m n v R b s →
      ∀ σ, OpBound (matrix N.chain σ) (2 * w d (len N.chain)) ∧
        OpBound (column N.chain b s σ) (3 * w d (len N.chain)) ∧
        RowBound (column N.chain b s σ) (3 * wRow d (len N.chain))

def SROddTransposeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (M : Mat d L) (a : ℝ),
    OpBound M a → OpBound (sRTranspose M) a

def sROddMeanOrder (p : Parameters) (d : Dim) (L : Side) (i : System) : Prop :=
  ∀ (n : ℕ) (U V : Spatial.Field d L) (a : ℝ), FieldFirst n U → FieldFirst n V →
    (∀ σ, (∑ x, U σ x) ≤ a * ∑ x, V σ x) →
      mean (fun x => expect p i ∅ (fun σ => U σ x)) ≤
        a * mean (fun x => expect p i ∅ (fun σ => V σ x))

def SROddMeanStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System),
    sRFinite (expect (d := d) (L := L) p i ∅) → sROddMeanOrder p d L i

def SROddToolsStatement : Prop :=
  ∀ᶠ d : Dim in atTop, ∀ (p : Parameters) (L : Side) (i : System),
    chainFacts d L → columnFacts d L → sRPathLaw p d L i → sRChainTools p d L i

end Parisi
