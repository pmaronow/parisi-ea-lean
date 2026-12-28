module
public import Parisi.OddIteration.Statements.Free

@[expose] public section
noncomputable section
namespace Parisi
open Spatial
variable {d : Dim} {L : Side}

def oiPZ (p : Parameters) (B : Finset (Torus d L)) (F : Form d L) (N : Node d L) : OiPair :=
  fun i => N.pin p i B F

def oiPLoss (x : OiData d L) (D P : ℝ) : OiPair :=
  fun i => budget d (D+P) x.m * eta d * hMoment x.p d L i x.m

def oiCert (x : OiData d L) (D P : ℝ) (B : Finset (Torus d L)) (F : Form d L) : OiCert :=
  oiPin x.p B F x.r x.m x.capN x.capV x.capR (oiPLoss x D P)

def oiKeep (E : Expansion d L) : Expansion d L := ⟨[], E.signals, E.correction⟩

def oiPinTerms (x : OiData d L) (t : ℕ) (N : Node d L) (E : Expansion d L) : Prop :=
  (∀ a ∈ E.signals, a.2.OK x.r x.m (x.slots t+4*x.m) (N.width+6*x.m)
    (8*x.rad t+4*x.m+3) ∧ 0 < len a.2.chain ∧
    radius a.2.shift.b ≤ 3*x.rad t ∧ radius a.2.shift.s ≤ 3*x.rad t) ∧
  E.correction.Valid (x.slots t+4*x.m) (8*x.rad t+4*x.m+3) ∧
  E.correction.width ≤ x.sites t+6*x.m

def oiPinSmall (x : OiData d L) (t b : ℕ) (E : Expansion d L) : Prop :=
  mass E.signals ≤ x.sites t * wordCost x.C (x.slots t) x.m ∧
  E.correction.mass ≤ ((x.sites t:ℝ)+b)^2 * wordCost x.C (x.slots t) x.m

def oiCompare (x : OiData d L) (B : Finset (Torus d L)) (A : ℕ) (K P : ℝ) : Prop :=
  ∀ (i : System) (a : ℕ), regime d (A+100) x.m B.card a →
    pinSumFacts x.p K P i B (A+100) x.m a

def oiPinSetup (x : OiData d L) (B : Finset (Torus d L)) (A : ℕ) (D P : ℝ) : Prop :=
  oiReady x ∧ oiReg x A B.card ∧ nearPins B ∧ 1 ≤ A ∧ 0 < D ∧ 0 < P ∧ oiScalars d

def oiWeakenFormStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Form d L) (n R n' R' : ℕ),
    n ≤ n' → R ≤ R' → F.Valid n R → F.Valid n' R'

def oiWeakenSignalStatement : Prop :=
  oiWeakenFormStatement →
  ∀ (d : Dim) (L : Side) (e : Emission d L) (r : Torus d L) (m n v R n' v' R' : ℕ),
    n ≤ n' → v ≤ v' → R ≤ R' → e.OK r m n v R → e.OK r m n' v' R'

def oiKeepGoodStatement : Prop :=
  oiWeakenFormStatement → oiWeakenSignalStatement →
  ∀ (d : Dim) (L : Side) (x : OiData d L) (t : ℕ) (N : Node d L) (E : Expansion d L)
    (F : Form d L), oiSpace x (t+1) → F.width + N.width ≤ x.sites t →
    oiPinTerms x t N E → oiGood F x.r x.m x.capN x.capV x.capR (oiKeep E)

def oiKeepWitnessStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : OiData d L) (t b : ℕ) (N : Node d L) (E : Expansion d L)
    (F : Form d L), oiReady x → t < 10*x.m^2 → F.width + N.width ≤ x.sites t →
    oiPinTerms x t N E → oiPinSmall x t b E →
    oiWitness F x.r x.m x.capN x.capV x.capR (x.cost b) (oiKeep E)

def oiKeepEvalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L))
    (F : Form d L) (E : Expansion d L),
    E.pinnedAt p i B F =
      evalList E.children (fun N => N.pin p i B F) + (oiKeep E).pinnedAt p i B F

def oiContractStatement : Prop :=
  ∀ (P : OiCert) (c q : ℝ) (z : OiPair), oiStable P → 0 ≤ c → 0 ≤ q → q ≤ 1 → P c z →
    P c (fun i => q*z i)

def oiPinStopStatement : Prop :=
  oiEmptyStatement → oiSignsStatement → oiStopStatement → oiBudgetStatement →
  ∀ (d : Dim) (L : Side) (x : OiData d L) (A h : ℕ) (D P : ℝ)
    (B : Finset (Torus d L)) (F : Form d L) (N : Node d L),
    oiPinSetup x B A D P → h = 2*x.m ∨ len N.chain = 4*x.m →
    (∀ i, |N.pin x.p i B F| ≤ budget d P x.m * (2 * eta d)^len N.chain) →
    oiCert x D P B F 1 (oiValue (oiPZ x.p B F) h N)

def oiPinResidualStatement : Prop :=
  oiKeepEvalStatement → oiSignsStatement → oiBudgetStatement → oiContractStatement →
  ∀ (d : Dim) (L : Side) (x : OiData d L) (A h : ℕ) (D P : ℝ)
    (B : Finset (Torus d L)) (F : Form d L) (N : Node d L) (E : Expansion d L),
    oiPinSetup x B A D P → 1 ≤ x.cost B.card → oiStable (oiCert x D P B F) →
    oiWitness F x.r x.m x.capN x.capV x.capR (x.cost B.card) (oiKeep E) →
    (∀ i, |N.pin x.p i B F - E.pinnedAt x.p i B F| ≤
      budget d D x.m * eta d * hMoment x.p d L i x.m) →
    oiCert x D P B F (x.cost B.card) (oiResidual (oiPZ x.p B F) h N E.children)

def oiPinRulesStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : OiData d L) (k A : ℕ) (K D P : ℝ)
    (B : Finset (Torus d L)) (F : Form d L), oiPinSetup x B A D P →
    auxFacts x.p d L → chainFacts d L → oiCompare x B A K P →
    oneStepPin x.p x.C D (A+100) d L →
    1 ≤ x.cost B.card ∧ oiStable (oiCert x D P B F) ∧
    oiRules x.m k (x.cost B.card) (oiCert x D P B F) (oiPZ x.p B F) (oiPTrack x F)

def oiPinFinishStatement : Prop :=
  oiPinCostStatement → oiBudgetStatement → oiSignsStatement →
  ∀ (d : Dim) (L : Side) (x : OiData d L) (A : ℕ) (D P : ℝ)
    (B : Finset (Torus d L)) (F : Form d L) (z : OiPair),
    oiPinSetup x B A D P → extended d A x.m B.card x.n x.v x.R →
    oiCert x D P B F (oiG x.C x.m x.n x.v B.card) z →
    ∃ E : Expansion d L, oiWitness F x.r x.m x.capN x.capV x.capR
      (budget d (oiOut x.C D P A) x.m) E ∧
      ∀ i, |z i - E.pinnedAt x.p i B F| ≤
        budget d (oiOut x.C D P A) x.m * eta d * hMoment x.p d L i x.m

def oiPinRootStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : OiData d L) (A : ℕ) (K D P : ℝ)
    (B : Finset (Torus d L)) (F : Form d L) (N : Node d L),
    oiPinSetup x B A D P → auxFacts x.p d L → chainFacts d L → oiCompare x B A K P →
    oneStepPin x.p x.C D (A+100) d L →
    pinInput B N F x.r A x.m x.n x.v x.R → starts N.chain → ends N.chain →
    ∃ E : Expansion d L, oiWitness F x.r x.m x.capN x.capV x.capR
      (budget d (oiOut x.C D P A) x.m) E ∧
      ∀ i, |N.pin x.p i B F - E.pinnedAt x.p i B F| ≤
        budget d (oiOut x.C D P A) x.m * eta d * hMoment x.p d L i x.m

end Parisi
