module
public import Parisi.Spatial.Fields

@[expose] public section
noncomputable section
namespace Parisi
open MeasureTheory Spatial

def oiTPrefixStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (f : Test d L), First n f →
    ∃ u : (↥(Finset.range n) → Spin (Torus d L)) → ℝ,
      ∀ σ : Config d L, f σ = u (fun a => σ a.val)

def oiTReplicaStatement : Prop :=
  ∀ (d : Dim) (L : Side) (I : Finset ℕ) (u : (↥I → Spin (Torus d L)) → ℝ),
    Measurable fun G : Law (Spin (Torus d L)) =>
      ∫ σ : Config d L, u (fun a => σ a.val) ∂(replicas G).toMeasure

def oiIntegrableStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (f : Test d L), First n f →
    (∀ G : Law (Spin (Torus d L)), Integrable f (replicas G).toMeasure) ∧
    ∀ G : Env d L → Law (Spin (Torus d L)), Measurable G →
      Integrable (fun ω => ∫ σ, f σ ∂(replicas (G ω)).toMeasure) (ambient d L)

def oiTIntegrableStatement : Prop :=
  oiTPrefixStatement → oiTReplicaStatement → oiIntegrableStatement

def oiExpectLinStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (n : ℕ) (f g : Test d L) (a : ℝ),
      First n f → First n g →
      expect p i B (fun σ => a * f σ + g σ) = a * expect p i B f + expect p i B g

def oiExpectDomStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (n : ℕ) (f g : Test d L),
      First n f → First n g → (∀ σ, |f σ| ≤ g σ) →
      |expect p i B f| ≤ expect p i B g

def oiExpectConstStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (a : ℝ), expect p i B (fun _ => a) = a

def oiTExpectStatement : Prop :=
  oiIntegrableStatement → oiExpectLinStatement ∧ oiExpectDomStatement ∧ oiExpectConstStatement

def oiTMeanSquareStatement : Prop :=
  oiExpectLinStatement → oiExpectDomStatement → oiExpectConstStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (i : System) (n : ℕ) (Z : Spatial.Field d L) (M : ℝ), FieldFirst n Z →
      (∀ σ, sizeSq (Z σ) ≤ M^2 * Fintype.card (Torus d L)) →
      normSq p i Z ≤ M^2

def oiQuadraticStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (i : System) (n : ℕ) (F Z : Spatial.Field d L), FieldFirst n F → FieldFirst n Z →
      ∀ t : ℝ, 0 ≤ normSq p i F * (t * t) +
        2 * mean (fun x => expect p i ∅ (fun σ => F σ x * Z σ x)) * t + normSq p i Z

def oiTQuadraticStatement : Prop :=
  oiExpectLinStatement → oiExpectDomStatement → oiQuadraticStatement

def oiTCauchyStatement : Prop :=
  oiQuadraticStatement → oiExpectConstStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (i : System) (n : ℕ) (Z : Spatial.Field d L) (M : ℝ), FieldFirst n Z → 0 ≤ M →
      normSq p i Z ≤ M^2 →
      (∀ F : Spatial.Field d L, FieldFirst n F →
        |mean (fun x => expect p i ∅ (fun σ => F σ x * Z σ x))| ≤ M * rms p i F) ∧
      mean (fun x => expect p i ∅ (fun σ => |Z σ x|)) ≤ M

def oiFormFirstStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Form d L) (n R : ℕ), F.Valid n R → FieldFirst n F.value

def oiTFormStatement : Prop :=
  oiFormFirstStatement ∧
    ∀ (d : Dim) (L : Side) (F : Form d L) (n R : ℕ), F.Small n R →
      ∀ σ x, |F.value σ x| ≤ 1

def oiTChainFirstStatement : Prop :=
  oiFormFirstStatement →
  ∀ (d : Dim) (L : Side) (J : Chain d L) (r : Torus d L) (n R : ℕ) (F : Spatial.Field d L),
    chainOK J r n R → FieldFirst n F → FieldFirst n (applyChain J F)

def oiTEnergyStatement : Prop :=
  ∀ (d : Dim) (L : Side) (J : Chain d L) (F : Spatial.Field d L) (M : ℝ),
    (∀ σ, OpBound (matrix J σ) M) → (∀ σ x, |F σ x| ≤ 1) →
    0 ≤ M ∧ ∀ σ, sizeSq (applyChain J F σ) ≤ M^2 * Fintype.card (Torus d L)

def oiTShiftStatement : Prop :=
  ∀ (d : Dim) (L : Side), chainFacts d L →
    ∀ (J : Chain d L) (r : Torus d L) (n R : ℕ) (F : Form d L), chainOK J r n R →
      ∀ σ a, applyChain J F.value (move σ a) 0 = applyChain J F.value σ a

def oiTInvariantStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (i : System) (n : ℕ) (Z : Spatial.Field d L), FieldFirst n Z →
      (∀ σ a, Z (move σ a) 0 = Z σ a) →
      expect p i ∅ (fun σ => |Z σ 0|) = mean (fun x => expect p i ∅ (fun σ => |Z σ x|))

def oiTPinStatement : Prop :=
  oiExpectDomStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (C D : ℝ) (A m n : ℕ) (f z : Test d L) (M : ℝ),
      pinSumFacts p C D i B A m n → First n f → First n z → (∀ σ, |f σ| ≤ 1) →
      expect p i ∅ (fun σ => |z σ|) ≤ M →
      |expect p i B (fun σ => f σ * z σ)| ≤ budget d D m * M

def oiTerminalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L → chainFacts d L →
    ∀ (N : Node d L) (r : Torus d L) (n v R : ℕ), N.OK r n v R →
      (∀ i (F : Spatial.Field d L), FieldFirst n F →
        |N.eval p i F| ≤ (2 * eta d)^(len N.chain) * rms p i F) ∧
      (∀ i (B : Finset (Torus d L)) (F : Form d L) (C D : ℝ) (A m : ℕ),
        F.Small n R → pinSumFacts p C D i B A m n →
        |N.pin p i B F| ≤ budget d D m * (2 * eta d)^(len N.chain))

def oiTerminalLeavesStatement : Prop :=
  oiTPrefixStatement ∧ oiTReplicaStatement ∧ oiTIntegrableStatement ∧ oiTExpectStatement ∧
  oiTMeanSquareStatement ∧ oiTQuadraticStatement ∧ oiTCauchyStatement ∧
  oiTFormStatement ∧ oiTChainFirstStatement ∧ oiTEnergyStatement ∧
  oiTShiftStatement ∧ oiTInvariantStatement ∧ oiTPinStatement

end Parisi
