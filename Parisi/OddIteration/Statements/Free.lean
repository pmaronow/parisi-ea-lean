module
public import Parisi.OddIteration.Statements.Collect
public import Parisi.OddIteration.Statements.Stage
public import Parisi.OddIteration.Statements.Ends

@[expose] public section
noncomputable section
namespace Parisi
open Spatial
variable {d : Dim} {L : Side}

def oiZ (p : Parameters) (F : Spatial.Field d L) (N : Node d L) : OiPair :=
  fun i => N.eval p i F

def oiFreeLoss (x : OiData d L) (k : ℕ) (F : Spatial.Field d L) : OiPair :=
  fun i => oiJ x.C x.m x.n x.v x.R * weightedError x.p i F k x.m

def oiSignsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), oiScalars d →
    0 ≤ eta d ∧ (∀ h, 0 ≤ oiDiscount d h ∧ oiDiscount d h ≤ 1) ∧
    ∀ (i : System) (m : ℕ), Real.rpow d.val (-(m:ℝ)) ≤ hMoment p d L i m ∧
      0 ≤ hMoment p d L i m

def oiOscStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (n : ℕ) (F : Spatial.Field d L),
    FieldFirst n F → 0 ≤ osc p i F

def oiWeightsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (n m : ℕ) (F : Spatial.Field d L),
    oiScalars d → FieldFirst n F →
    ∀ k : ℕ, 0 ≤ weightedError p i F k m ∧
      eta d * Real.rpow d.val (-(m:ℝ)) * rms p i F ≤ weightedError p i F k m ∧
      ∀ h j : ℕ, (0 < k → j = 0 → 0 < h) →
        oiDiscount d h * weightedError p i F j m ≤ weightedError p i F k m

def oiWeightBoundStatement : Prop :=
  oiSignsStatement → oiOscStatement → oiResetStatement → oiWeightsStatement

def oiFreeStopStatement : Prop :=
  oiSignsStatement → oiWeightsStatement → oiStopStatement →
  ∀ (d : Dim) (L : Side) (x : OiData d L) (k h : ℕ) (F : Spatial.Field d L)
    (N : Node d L), oiScalars d → 4 ≤ x.m → FieldFirst x.n F →
    1 ≤ oiJ x.C x.m x.n x.v x.R → h = 2*x.m ∨ len N.chain = 4*x.m →
    (∀ i, |N.eval x.p i F| ≤ (2 * eta d)^len N.chain * rms x.p i F) →
    oiFree (oiFreeLoss x k F) 1 (oiValue (oiZ x.p F) h N)

def oiFreeResidualStatement : Prop :=
  oiSignsStatement → oiWeightsStatement →
  ∀ (d : Dim) (L : Side) (x : OiData d L) (k h : ℕ) (F : Spatial.Field d L)
    (N : Node d L) (E : Expansion d L) (u : ℝ), oiScalars d → FieldFirst x.n F →
    (0 < k → len N.chain = 0 → 0 < h) → 1 ≤ x.cost 0 →
    0 ≤ u → u ≤ oiJ x.C x.m x.n x.v x.R →
    (∀ i, |N.eval x.p i F - E.regular x.p i F| ≤
      u * weightedError x.p i F (len N.chain) x.m) →
    oiFree (oiFreeLoss x k F) (x.cost 0) (oiResidual (oiZ x.p F) h N E.children)

def oiFreePrefactorStatement : Prop :=
  ∀ (C : ℝ) (m n v R : ℕ), 0 < C →
    0 ≤ (v:ℝ)^2 * wordCost C n m * (1+3*(R:ℝ))^m

def oiFreeRulesStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : OiData d L) (k : ℕ) (F : Spatial.Field d L),
    oiReady x → oiScalars d → auxFacts x.p d L → chainFacts d L →
    oneStep x.p x.C d L → FieldFirst x.n F →
    1 ≤ x.cost 0 ∧ oiStable (oiFree (oiFreeLoss x k F)) ∧
    oiRules x.m k (x.cost 0) (oiFree (oiFreeLoss x k F)) (oiZ x.p F) (oiTrack x)

def oiFreeFinishStatement : Prop :=
  oiWeightsStatement → oiFreeCostStatement →
  ∀ (d : Dim) (L : Side) (x : OiData d L) (F : Spatial.Field d L) (N : Node d L),
    oiReady x → oiScalars d → FieldFirst x.n F →
    oiFree (oiFreeLoss x (len N.chain) F) (oiG x.C x.m x.n x.v 0) (oiZ x.p F N) →
    ∀ i, |N.eval x.p i F| ≤ Real.rpow (Xi x.m x.n x.v x.R) (oiFreeExp x.C) *
      weightedError x.p i F (len N.chain) x.m

def oiFreeRootStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : OiData d L) (N : Node d L) (F : Spatial.Field d L),
    oiReady x → oiScalars d → auxFacts x.p d L → chainFacts d L →
    oneStep x.p x.C d L → FieldFirst x.n F →
    N.OK x.r x.n x.v x.R → len N.chain ≤ 4*x.m →
    ∀ i, |N.eval x.p i F| ≤ Real.rpow (Xi x.m x.n x.v x.R) (oiFreeExp x.C) *
      weightedError x.p i F (len N.chain) x.m

end Parisi
