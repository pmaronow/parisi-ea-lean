module
public import Parisi.OddIteration.Statements.Tree
public import Parisi.OddIteration.Statements.Terminal

@[expose] public section
noncomputable section
namespace Parisi
open Spatial
variable {d : Dim} {L : Side}

def oiFree (loss : OiPair) : OiCert := fun c z => ∀ i, |z i| ≤ c * loss i

def oiGood (F : Form d L) (r : Torus d L) (m n v R : ℕ) (E : Expansion d L) : Prop :=
  E.children = [] ∧
  (∀ a ∈ E.signals, 0 < len a.2.chain ∧ a.2.OK r m n v R ∧
    F.width + chainWidth a.2.chain ≤ v) ∧
  E.correction.Valid n R ∧ E.correction.width ≤ v

def oiWitness (F : Form d L) (r : Torus d L) (m n v R : ℕ) (c : ℝ)
    (E : Expansion d L) : Prop :=
  oiGood F r m n v R E ∧ mass E.signals ≤ c ∧ E.correction.mass ≤ c

def oiPin (p : Parameters) (B : Finset (Torus d L)) (F : Form d L) (r : Torus d L)
    (m n v R : ℕ) (loss : OiPair) : OiCert := fun c z =>
  ∃ E : Expansion d L, oiWitness F r m n v R c E ∧
    oiFree loss c (fun i => z i - E.pinnedAt p i B F)

def oiEmpty (d : Dim) (L : Side) : Expansion d L := ⟨[], [], ⟨0, []⟩⟩

def oiCombine (s : ℝ) (E G : Expansion d L) : Expansion d L :=
  ⟨[], (E.signals.map fun a => (s * a.1, a.2)) ++ G.signals,
    ⟨max E.correction.width G.correction.width,
      (E.correction.atoms.map fun a => {a with scalar := s * a.scalar}) ++
        G.correction.atoms⟩⟩

def oiFreeStableStatement : Prop :=
  ∀ loss : OiPair, (∀ i, 0 ≤ loss i) → oiStable (oiFree loss)

def oiEmptyStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Form d L) (r : Torus d L) (m n v R : ℕ),
    oiWitness F r m n v R 0 (oiEmpty d L) ∧
    ∀ p i B, (oiEmpty d L).pinnedAt p i B F = 0

def oiCombineGoodStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Form d L) (r : Torus d L) (m n v R : ℕ)
    (s : ℝ) (E G : Expansion d L), oiGood F r m n v R E → oiGood F r m n v R G →
    oiGood F r m n v R (oiCombine s E G)

def oiCombineMassStatement : Prop :=
  ∀ (d : Dim) (L : Side) (s : ℝ) (E G : Expansion d L),
    mass (oiCombine s E G).signals = |s| * mass E.signals + mass G.signals ∧
    (oiCombine s E G).correction.mass = |s| * E.correction.mass + G.correction.mass

def oiCombineValueStatement : Prop :=
  ∀ (d : Dim) (L : Side) (s : ℝ) (E G : Expansion d L),
    (∀ (σ : Config d L) x, (oiCombine s E G).correction.value σ x =
      s * E.correction.value σ x + G.correction.value σ x) ∧
    ∀ f : Emission d L → ℝ, evalList (oiCombine s E G).signals f =
      s * evalList E.signals f + evalList G.signals f

def oiCombineEvalStatement : Prop :=
  oiFormFirstStatement → oiExpectLinStatement → oiCombineValueStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (F : Form d L) (n R : ℕ)
      (s : ℝ) (E G : Expansion d L), E.children = [] → G.children = [] →
      E.correction.Valid n R → G.correction.Valid n R →
      (oiCombine s E G).pinnedAt p i B F = s * E.pinnedAt p i B F + G.pinnedAt p i B F

def oiMergeStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (B : Finset (Torus d L)) (F : Form d L) (r : Torus d L) (m n v R : ℕ)
      (s a b : ℝ) (E G : Expansion d L),
      oiWitness F r m n v R a E → oiWitness F r m n v R b G →
      oiWitness F r m n v R (|s| * a+b) (oiCombine s E G) ∧
      ∀ i, (oiCombine s E G).pinnedAt p i B F = s * E.pinnedAt p i B F + G.pinnedAt p i B F

def oiPinStableStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (B : Finset (Torus d L)) (F : Form d L) (r : Torus d L) (m n v R : ℕ)
      (loss : OiPair), (∀ i, 0 ≤ loss i) → oiStable (oiPin p B F r m n v R loss)

def oiStableLiftStatement : Prop :=
  oiFreeStableStatement → oiEmptyStatement → oiMergeStatement → oiPinStableStatement

def oiCollectStatement : Prop :=
  oiFreeStableStatement ∧ oiEmptyStatement ∧ oiPinStableStatement

end Parisi
